import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Second kernel pass over the Levi package

Run from the project root after building the library. Only external dependencies
are imported into the starting environment. Local object files are read as data,
including private declarations and generated auxiliaries irrespective of their
namespace. No local environment extensions or initializers are run.

Lean 4.19's replay skips partial and unsafe constants. This program reports the corresponding
compiler helpers separately, and rejects project axioms and dependencies outside the three usual
logical axioms. It checks the compiled files, so first build from the sources
to be audited.
-/
open Lean

private def progress (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

private def readProject : IO (Array (Name × ModuleData) × Array Import) := do
  unless ← System.FilePath.pathExists "Levi.lean" do
    throw <| IO.userError "Run Replay.lean in the project root containing Levi.lean"
  let mut todo := #[`Levi]
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  let mut modules := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let file ← findOLean name
    unless ← file.pathExists do
      throw <| IO.userError s!"Missing object file for {name} at {file}"
    let (mod, _) ← readModuleData file
    modules := modules.push (name, mod)
    for imp in mod.imports do
      if imp.runtimeOnly then continue
      let n := imp.module
      if n.getRoot == `Levi then
        todo := todo.push n
      else
        unless n.getRoot == `Mathlib || n == `Init do
          throw <| IO.userError s!"Unexpected dependency {n} in {name}"
        external := external.insert n
  let mut sources : NameSet := {}
  sources := sources.insert `Levi
  for file in ← System.FilePath.walkDir "Levi" do
    if file.extension == some "lean" then
      let n := (file.withExtension "").components.foldl Name.str Name.anonymous
      sources := sources.insert n
      unless seen.contains n do
        throw <| IO.userError s!"Source {file} omitted from the compiled Levi import closure"
  for n in seen do
    unless sources.contains n do
      throw <| IO.userError s!"Compiled local module {n} has no matching source"
  if modules.size ≤ 1 || external.isEmpty then
    throw <| IO.userError "Empty Levi package or missing external imports"
  return (modules, external.toArray.map fun n => { module := n })


private def inDependencyOrder (modules : Array (Name × ModuleData)) :
    IO (Array (Name × ModuleData)) := do
  let mut pending := modules
  let mut sorted := #[]
  let mut done : NameSet := {}
  while !pending.isEmpty do
    let mut later := #[]
    for (n, mod) in pending do
      if mod.imports.all fun i => i.runtimeOnly || i.module.getRoot != `Levi ||
          done.contains i.module then
        done := done.insert n
        sorted := sorted.push (n, mod)
      else
        later := later.push (n, mod)
    if later.size == pending.size then
      throw <| IO.userError s!"Unresolved module imports for {later.map Prod.fst}"
    pending := later
  return sorted

private structure Counts where
  declarations : Nat := 0
  duplicates : Nat := 0
  unsafeHelpers : Nat := 0
  partialHelpers : Nat := 0

/-- Like the ordinary importer, allow the same equation theorem in multiple
modules. Check every repeated proof again under a fresh name. -/
private def repeated (prev c : ConstantInfo) (idx : Nat) : IO ConstantInfo := do
  if let .thmInfo t := c then
    if let .thmInfo s := prev then
      if t.name == s.name && t.type == s.type && t.levelParams == s.levelParams &&
          t.all == s.all then
        let n := Name.num `_LeviReplayDuplicate idx
        return .thmInfo { t with name := n, all := [n] }
  throw <| IO.userError s!"Conflicting declaration {c.name}"

private def replayModule (base : Environment) (mod : ModuleData) (counts : Counts) :
    IO (Environment × Counts × Array Name) := do
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := counts
  for c in mod.constants do
    let n := c.name
    if c.isUnsafe || c.isPartial then
      let last := n.getString!
      if c.isPartial && last == "_unsafe_rec" then
        count := {count with partialHelpers := count.partialHelpers + 1}
      else if c.isUnsafe && (last == "_cstage1" || last == "_cstage2" ||
          last.startsWith "_elambda_" || last.startsWith "_spec_") then
        count := {count with unsafeHelpers := count.unsafeHelpers + 1}
      else
        throw <| IO.userError s!"Unexpected unsafe or partial definition {n}"
      continue
    if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {n}"
    let mut fresh := c
    if let some prev := base.toKernelEnv.find? n then
      fresh ← repeated prev c count.duplicates
      count := {count with duplicates := count.duplicates + 1}
    if decls.contains fresh.name || (base.toKernelEnv.find? fresh.name).isSome then
      throw <| IO.userError s!"Unexpected repeated declaration {fresh.name}"
    decls := decls.insert fresh.name fresh
  let checked ← base.replay decls
  for (n, _) in decls do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Replay omitted declaration {n}"
  count := {count with declarations := count.declarations + decls.size}
  -- Start a fresh module context while preserving the accumulated kernel state.
  -- Private declarations in different modules can have the same user name.
  return (Environment.ofKernelEnv checked.toKernelEnv, count, decls.keysArray)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (modules, imports) ← readProject
  let ordered ← inDependencyOrder modules
  progress s!"Found {ordered.size} Levi modules. Loading external dependencies."
  let base ← importModules imports {} (trustLevel := 0) (loadExts := false)
  for n in base.header.moduleNames do
    if n.getRoot == `Levi then
      throw <| IO.userError s!"Local module {n} already present in trusted dependencies"
  let mut checked := base
  let mut counts : Counts := {}
  let mut names := #[]
  let mut done := 0
  for (n, mod) in ordered do
    try
      let (next, tally, cs) ← replayModule checked mod counts
      checked := next
      counts := tally
      names := names ++ cs
    catch e =>
      throw <| IO.userError s!"Kernel replay failed in {n}\n{e}"
    done := done + 1
    if done % 25 == 0 || done == ordered.size then
      progress s!"{done}/{ordered.size} modules, {counts.declarations} declarations checked."
  if names.isEmpty then throw <| IO.userError "No project declarations to replay"
  let mut state : CollectAxioms.State := {}
  for n in names do
    state := ((CollectAxioms.collect n).run checked).run state |>.2
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom dependency {ax}"
  progress s!"Compiler helpers excluded by Lean Replay: {counts.unsafeHelpers} unsafe, {counts.partialHelpers} partial."
  progress s!"Verified {counts.declarations} declarations, including {counts.duplicates} repeated theorem proofs."
  progress s!"Axiom dependencies {state.axioms}."
