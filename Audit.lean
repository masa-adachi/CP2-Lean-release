import Levi
import Lean.Util.CollectAxioms

/-!
# Axiom audit for the whole library

The first check shares one traversal across every theorem of every Levi
module, including generated declarations. The individual reports below
use Lean's standard command independently for the main results.
-/
open Lean

/-- Select declarations by the module in which they were emitted. A
namespace filter would miss private theorems and generated auxiliaries. -/
private def projectTheorems (env : Environment) :
    Elab.Command.CommandElabM (Nat × Array Name) := do
  let mut roots := #[]
  let mut modules := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Levi).isPrefixOf m then
      modules := modules + 1
      for n in md.constNames do
        match env.checked.get.find? n with
        | some (.thmInfo _) => roots := roots.push n
        | some (.axiomInfo a) =>
          -- Lean imports compiler helpers as unsafe axioms. Replay.lean
          -- checks their provenance. The traversal below rejects *any*
          -- such name reached from a theorem.
          unless a.isUnsafe do throwError "Unexpected project axiom {n} in {m}"
        | none => throwError "Missing declaration {n} in {m}"
        | _ => pure ()
  if roots.isEmpty then throwError "No local theorems found"
  return (modules, roots)

/-- Require the imports to cover the entire source tree. Test the actual
environment, so adding a file cannot silently narrow the audit. -/
private def checkSources (env : Environment) (modules : Nat) :
    Elab.Command.CommandElabM Unit := do
  let imported := env.header.moduleNames
  let mut count := 1
  unless imported.contains `Levi do throwError "Missing root module Levi"
  for file in ← System.FilePath.walkDir "Levi" do
    if file.extension != some "lean" then continue
    let name := (file.withExtension "").components.foldl Name.str Name.anonymous
    unless imported.contains name do throwError "Unimported source {file}"
    count := count + 1
  unless count == modules do
    throwError "Found {count} local sources but loaded {modules} Levi modules"

run_cmd do
  let env ← getEnv
  let (modules, roots) ← projectTheorems env
  checkSources env modules
  let visit : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in state.axioms do
    unless allowed.contains n do throwError "Unexpected transitive axiom: {n}"
  logInfo m!"Checked {modules} Levi modules including the root. {roots.size} kernel theorems (including generated lemmas)."
  logInfo m!"Transitive axioms: {state.axioms}"

-- The geometric obstruction and its integral identity.
#print axioms Levi.CP2.ConeMetric.proposition_4_2
#print axioms Levi.CP2.ConeMetric.compact_5_2
#print axioms Levi.CP2.Bundle.equation_6_5
#print axioms Levi.CP2.Bundle.global_6_6
#print axioms Levi.CP2.Bundle.trace_corrected
#print axioms Levi.CP2.Bundle.density_nonpos
#print axioms Levi.CP2.Bundle.exact_chart
#print axioms Levi.CP2.Bundle.cancellation_near
#print axioms Levi.CP2.Bundle.xi_integrable
#print axioms Levi.CP2.Bundle.density_integrable
#print axioms Levi.CP2.Bundle.cutoff_limit
#print axioms Levi.CP2.Bundle.equation_6_9
#print axioms Levi.CP2.Bundle.no_witness

-- Theorem A for homogeneous forms and compatible flow boxes.
#print axioms Levi.CP2.Presents.noRegularCompact
#print axioms Levi.CP2.minimalSetConjecture
#print axioms Levi.CP2.Manuscript.theoremA
#print axioms Levi.CP2.Form.hasPresentation
#print axioms Levi.CP2.Manuscript.straightening
#print axioms Levi.CP2.Form.hitsSingularities
#print axioms Levi.CP2.Manuscript.theoremA_paths

-- Earlier reductions for Theorem B.
#print axioms Levi.CP2.Form.noSmoothTangent
#print axioms Levi.CP2.SmoothLeviFlat.not_extends
#print axioms Levi.CP2.Manuscript.theoremB_of_contact_and_extension
#print axioms Levi.CP2.SmoothLeviFlat.no_matching_patch
#print axioms Levi.CP2.SmoothLeviFlat.no_slope_germs
#print axioms Levi.CP2.Manuscript.theoremB_of_collar_and_one_slope

-- Extension of the smooth direction to a connected neighborhood.
#print axioms Levi.CP2.Nine.derivative_lt
#print axioms Levi.CP2.Nine.finite_uniform_bounds
#print axioms Levi.CP2.Nine.centered_charts
#print axioms Levi.CP2.Nine.uniform_series
#print axioms Levi.CP2.Nine.extend_series
#print axioms Levi.CP2.SmoothLeviFlat.collar
#print axioms Levi.CP2.Manuscript.proposition_7_1

-- Local rationality from analytic discs.
#print axioms Levi.CP2.Ten.tube_of_discs
#print axioms Levi.CP2.Ten.atlas
#print axioms Levi.CP2.Ten.kill_jets
#print axioms Levi.CP2.Ten.dim_section
#print axioms Levi.CP2.Ten.count
#print axioms Levi.CP2.Ten.analytic_dependence
#print axioms Levi.CP2.Ten.radial_poly
#print axioms Levi.CP2.Ten.poly_identity
#print axioms Levi.CP2.Ten.many_blocks
#print axioms Levi.CP2.Ten.rational_germs
#print axioms Levi.CP2.Ten.rational_slope
#print axioms Levi.CP2.Ten.slope_germs_of_discs
#print axioms Levi.CP2.Ten.slope_germs

-- Theorem B and the two original goals.
#print axioms Levi.CP2.Manuscript.one_slope_extension
#print axioms Levi.CP2.Manuscript.theoremB
#print axioms Levi.CP2.smoothNonexistence
#print axioms Levi.CP2.noSmoothLeviFlat
#print axioms Levi.CP2.both_conjectures
#print axioms Levi.CP2.RealPlaquePatch.toSmooth
#print axioms Levi.CP2.noRealPlaqueLeviFlat

-- Theorem A in local coordinates and the paired local result.
#print axioms Levi.CP2.MatchesOn.regular
#print axioms Levi.CP2.TangentDiscs.regularCompact
#print axioms Levi.CP2.noCompactTangentDiscs
#print axioms Levi.CP2.ConeAtlas.coeff_point
#print axioms Levi.CP2.CoordField.line
#print axioms Levi.CP2.Directs.tangentDiscs
#print axioms Levi.CP2.HolomorphicBoxes.noRegularCompact
#print axioms Levi.CP2.HolomorphicBoxes.noExceptional
#print axioms Levi.CP2.Manuscript.theoremA_local
#print axioms Levi.CP2.both_local

-- Cone metrics on a pencil. The obstruction has explicit geometric inputs.
#print axioms Levi.ConePencil.normalized_center_off
#print axioms Levi.ConePencil.cone_angle
#print axioms Levi.ConePencil.complete_of_boundary_asymptotic
#print axioms Levi.ConePencil.ConeCollar.solve
#print axioms Levi.ConePencil.MovingLimits.mixed_regular
#print axioms Levi.ConePencil.Surviving.Precompact.converges
#print axioms Levi.ConePencil.variation_intrinsic
#print axioms Levi.ConePencil.RegularFiber.equation_9
#print axioms Levi.ConePencil.SimpleCluster.equation_11
#print axioms Levi.ConePencil.CenterData.equation_13
#print axioms Levi.ConePencil.cubic_residue
#print axioms Levi.ConePencil.BoundaryPiece.uniform_estimate
#print axioms Levi.ConePencil.CriticalFiber.has_limit
#print axioms Levi.ConePencil.no_cone_pencil

-- The centered pencil, ordinary metrics and remaining variation hypotheses.
#print axioms Levi.ConePencil.select_center
#print axioms Levi.ConePencil.RealBoxes.straighten
#print axioms Levi.ConePencil.AtCenter.finite_multiple
#print axioms Levi.ConePencil.no_pencil_atlas
#print axioms Levi.ConePencil.exists_obstructed_pencil
#print axioms Levi.ConePencil.ConeCollar.solve_unconditional
#print axioms Levi.ConePencil.StraightBoundary.solve_all
#print axioms Levi.ConePencil.FiberSolution.angle
#print axioms Levi.ConePencil.FiberSolution.complete
#print axioms Levi.ConePencil.SolvedFiber.unique
#print axioms Levi.ConePencil.QuotientBounds.limit
#print axioms Levi.ConePencil.MetricFamily.ChamberData.interior
#print axioms Levi.ConePencil.CutCharts.degree
#print axioms Levi.ConePencil.InteriorChart.limit
#print axioms Levi.ConePencil.Degeneration.has_limit
#print axioms Levi.ConePencil.GenericCenter.construct_pencil
#print axioms Levi.ConePencil.SolvedPencil.curvature
#print axioms Levi.ConePencil.solved_pencil_obstruction
#print axioms Levi.ConePencil.cone_pencil_nonexistence
#print axioms Levi.ConePencil.FiberSolution.distance_limit
#print axioms Levi.ConePencil.SolvedPencil.local_smooth
#print axioms Levi.ConePencil.SolvedPencil.local_equation
#print axioms Levi.ConePencil.metric_estimates_obstruction
#print axioms Levi.ConePencil.cone_metric_criterion

-- Real analytic hypersurfaces and the cone metric proof.
#print axioms Levi.ConePencil.real_surface_extension
#print axioms Levi.ConePencil.real_surface_patch
#print axioms Levi.ConePencil.AnalyticHypersurface.regular_compact
#print axioms Levi.ConePencil.AnalyticHypersurface.submersion_of_atlas
#print axioms Levi.ConePencil.submersion_iff_analytic
#print axioms Levi.CP2.SmoothLeviFlat.pencilSides
#print axioms Levi.ConePencil.RealBoxes.leaf_motion
#print axioms Levi.ConePencil.HeightRegions.Pair.estimates
#print axioms Levi.ConePencil.InteriorQuotient.moving_of_trace
#print axioms Levi.ConePencil.SolvedPencil.OrdinaryDomain.comparison
#print axioms Levi.ConePencil.SolvedPencil.ordinary_estimates
#print axioms Levi.ConePencil.GenericCenter.degeneration
#print axioms Levi.ConePencil.SolvedPencil.residue
#print axioms Levi.ConePencil.SolvedPencil.no_estimates_of_sides
#print axioms Levi.ConePencil.cone_metric_nonexistence
#print axioms Levi.ConePencil.no_invariant_analytic
#print axioms Levi.ConePencil.no_invariant_hypersurface
#print axioms Levi.CP2.SmoothLeviFlat.pencil_extension
#print axioms Levi.ConePencil.no_analytic_levi_flat
#print axioms Levi.ConePencil.no_real_analytic_levi_flat
#print axioms Levi.ConePencil.no_real_analytic_plaques
