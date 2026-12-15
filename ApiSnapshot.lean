import Levi
import Lean.DeclarationRange
import Lean.PrettyPrinter

/-!
# Public declarations in the built Levi library

Run `lake env lean ApiSnapshot.lean` in both builds. The first tab-separated
column is the declaration name. Sort both files with `LC_ALL=C sort` before
using `comm -23 old new` to detect removed or changed signatures.

Only public declarations with source ranges are included. This includes
constructors and field projections. Proofs and definition bodies are outside
the comparison. By default we serialize elaborated types, including implicit
arguments, universe levels and binder information. Bound variables use de
Bruijn indices. Macro scopes on binders and syntax metadata are discarded.
For a smaller, human-oriented listing, set `LEAN_API_PRETTY=1`.
-/

open Lean
namespace ApiSnapshot

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo d => if d.hints.isAbbrev then "abbrev" else "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"
  | .recInfo _ => "recursor"

private def binder (n : Name) (bi : BinderInfo) (ty : String) : String :=
  let s := s!"{n.eraseMacroScopes} : {ty}"
  match bi with
  | .default => "(" ++ s ++ ")"
  | .implicit => "{" ++ s ++ "}"
  | .strictImplicit => "⦃" ++ s ++ "⦄"
  | .instImplicit => "[" ++ s ++ "]"

private def signature : Expr → String
  | .bvar i => s!"#{i}"
  | .app f x => s!"({signature f} {signature x})"
  | .lam n t b bi => s!"(fun {binder n bi (signature t)} => {signature b})"
  | .forallE n t b bi => s!"(∀ {binder n bi (signature t)}, {signature b})"
  | .letE n t v b _ => s!"(let {binder n .default (signature t)} := {signature v} in {signature b})"
  | .proj n i e => s!"({n}.{i} {signature e})"
  | .mdata _ e => signature e
  | e => toString e

private def oneLine (s : String) : String :=
  ((s.replace "\n" " ").replace "\r" " ").replace "\t" " "

set_option maxHeartbeats 0 in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  let pretty := (← IO.getEnv "LEAN_API_PRETTY") == some "1"
  let env ← getEnv
  let mut names : NameSet := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !(`Levi).isPrefixOf m then continue
    for n in md.constNames do
      if n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n then continue
      if (← findDeclarationRangesCore? n).isSome then names := names.insert n
  if names.isEmpty then throwError "No public Levi declarations found"
  for n in names.toArray.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then continue
    if ci.type.hasMVar || ci.type.hasFVar then throwError "Open type for {n}"
    let ty ← if pretty then Elab.Command.liftTermElabM do
        return (← PrettyPrinter.ppSignature n).fmt.pretty 1000000
      else pure (signature ci.type)
    IO.println s!"{n}\t{kind ci}\t{ci.levelParams}\t{oneLine ty}"

end ApiSnapshot
