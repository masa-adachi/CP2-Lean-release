import Levi.ManuscriptConclusion
import Levi.PencilConclusion
import Levi.PencilCriterion
import Levi.PencilTheorem
import Levi.PencilChamber
import Lean.Util.CollectAxioms

/-!
# Dependency checks for Theorems A and B and the independent pencil obstruction

Each check follows constants in both the statement and the proof. A fresh
visited set for each target keeps the reachability tests independent.
-/
open Lean

private def checkRoute (target : Name) (required excluded : Array Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  unless (env.checked.get.find? target).any (·.isTheorem) do
    throwError "Expected a kernel theorem: {target}"
  for n in required ++ excluded do
    unless (env.checked.get.find? n).isSome do throwError "Unknown declaration {n}"
  let (_, state) := ((CollectAxioms.collect target).run env).run {}
  for n in required do
    unless state.visited.contains n do throwError "{target} does not reach {n}"
  for n in excluded do
    if state.visited.contains n then throwError "{target} reaches {n}"
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected logical dependency {n} in {target}"
  logInfo m!"Verified route of {target}. Logical dependencies {state.axioms}"
  logInfo m!"Required {required}"
  logInfo m!"Excluded {excluded}"

run_cmd do
  let homogeneousA := `Levi.CP2.minimalSetConjecture
  let pathsA := `Levi.CP2.Manuscript.theoremA_paths
  let localA := `Levi.CP2.Manuscript.theoremA_local
  let smoothB := `Levi.CP2.smoothNonexistence
  let realB := `Levi.CP2.noRealPlaqueLeviFlat
  let collar := `Levi.CP2.Manuscript.proposition_7_1
  let slope := `Levi.CP2.Manuscript.one_slope_extension

  -- Neither original theorem should rely on the earlier abstract inputs.
  let inputs := #[`Levi.CP2.Manuscript.SectionSix, `Levi.CP2.Manuscript.FormInput,
    `Levi.CP2.Manuscript.Straightening, `Levi.CP2.Manuscript.LocalContactInput,
    `Levi.CP2.Manuscript.MeromorphicInput]
  let obstruction := #[`Levi.CP2.Bundle.equation_6_9, `Levi.CP2.Bundle.no_witness]

  -- Homogeneous A requires the integral proof. The path version must
  -- additionally construct its atlas and compare the two leaf notions.
  let integral := #[`Levi.CP2.ConeMetric.proposition_4_2, `Levi.CP2.ConeMetric.proposition_5_2,
    `Levi.CP2.Bundle.equation_6_5, `Levi.CP2.Bundle.global_6_6, `Levi.CP2.Bundle.trace_corrected,
    `Levi.CP2.Bundle.density_nonpos, `Levi.CP2.Bundle.exact_chart, `Levi.CP2.Bundle.cancellation_near,
    `Levi.CP2.Bundle.patch_limit] ++ obstruction
  let paths := #[`Levi.CP2.Form.hasPresentation, `Levi.CP2.Bundle.implicit_paths,
    `Levi.CP2.Bundle.analytic_flow, `Levi.CP2.Presents.pathLeaf_eq]
  let exclusionsA := inputs ++ #[`Levi.CP2.Manuscript.minimal_of_section_six,
    `Levi.CP2.Manuscript.section_six_iff_minimal, `Levi.CP2.Manuscript.OneSlopeExtension,
    `Levi.CP2.Manuscript.CollarExtension]
  checkRoute homogeneousA integral exclusionsA
  checkRoute pathsA (integral ++ paths) exclusionsA

  -- Test each extension independently of the other and of the final proofs.
  let exclusions := inputs ++ #[`Levi.CP2.Manuscript.Preparation, `Levi.CP2.Manuscript.Globalization]
  let noGoals := exclusions ++ #[homogeneousA, pathsA, smoothB, localA, realB,
    `Levi.CP2.SmoothLeviFlat.no_slope_germs]
  let analytic := #[`Levi.CP2.Nine.uniform_series, `Levi.CP2.Nine.derivative_lt,
    `Levi.CP2.Nine.extend_series, `Levi.CP2.SmoothLeviFlat.collar]
  let rational := #[`Levi.CP2.Ten.tube_of_discs, `Levi.CP2.Ten.atlas, `Levi.CP2.Ten.dim_section,
    `Levi.CP2.Ten.many_blocks, `Levi.CP2.Ten.rational_slope, `Levi.CP2.Ten.slope_germs_of_discs]
  checkRoute collar analytic (noGoals.push slope)
  checkRoute slope rational (noGoals.push collar)

  -- The two versions of B share a proof after converting the real plaques.
  let core := obstruction ++ #[`Levi.CP2.Form.hasPresentation,
    `Levi.CP2.ConnectedLineField.near, `Levi.CP2.ConnectedLineField.form_of_germs]
  let hypersurface := analytic ++ rational ++ core ++ #[collar, slope, homogeneousA,
    `Levi.CP2.SmoothLeviFlat.no_slope_germs, `Levi.CP2.Presents.extends_of_match]
  checkRoute smoothB hypersurface exclusions
  checkRoute realB (hypersurface ++ #[smoothB, `Levi.CP2.RealPlaquePatch.toSmooth]) exclusions

  -- Local A uses rationality directly on the discs from the given atlas.
  let atlas := #[`Levi.CP2.LiftedBoxes.plaqueDisc, `Levi.CP2.ConeAtlas.plaque_germ,
    `Levi.CP2.ConeAtlas.coeff_point, `Levi.CP2.CoordField.line,
    `Levi.CP2.Directs.tangentDiscs, `Levi.CP2.noCompactTangentDiscs,
    `Levi.CP2.MatchesOn.regular, `Levi.CP2.TangentDiscs.regularCompact]
  checkRoute localA (core ++ rational ++ atlas) (exclusions ++ #[collar, slope, smoothB, realB])

  -- Follow the pencil proof from genuine local inputs. The nonexistence
  -- results and the bundle integral used in the other proof are excluded.
  let avoid := noGoals ++ obstruction ++ #[collar, slope,
    `Levi.CP2.Presents.noRegularCompact, `Levi.CP2.noCompactTangentDiscs,
    `Levi.CP2.ConeMetric.proposition_4_2]
  let chambers := #[`Levi.ConePencil.Chamber.equation_9,
    `Levi.ConePencil.moving_sum, `Levi.ConePencil.MetricFamily.Interior.equation,
    `Levi.ConePencil.equation_3, `Levi.ConePencil.source_U_one,
    `Levi.ConePencil.MetricFamily.Equation.equation_6, `Levi.ConePencil.green,
    `Levi.ConePencil.flux_eq, `Levi.ConePencil.PuncturedGreen.energy_identity]
  let critical := #[`Levi.ConePencil.CriticalFiber.has_limit,
    `Levi.ConePencil.SimpleCluster.equation_11, `Levi.ConePencil.PolarTrace.disk_green,
    `Levi.ConePencil.ContactData.derivative_tendsto, `Levi.ConePencil.equation_16,
    `Levi.ConePencil.BoundaryPiece.compared, `Levi.CP2.ConeMetric.flat_gradient]
  let residue := #[`Levi.ConePencil.homogeneous_transition,
    `Levi.ConePencil.ExceptionalChart.expansion, `Levi.ConePencil.exceptional_branch,
    `Levi.ConePencil.coeff_frame, `Levi.ConePencil.inverse_chart_limit]
  let stokes := #[`Levi.ConePencil.Thin.of_arcs, `Levi.ConePencil.extend_coefficient,
    `Levi.ConePencil.flux_eq_integral, `Levi.ConePencil.flux_across,
    `Levi.ConePencil.flux_negative]
  checkRoute `Levi.ConePencil.no_cone_pencil (chambers ++ critical ++ residue ++ stokes) avoid
  checkRoute `Levi.ConePencil.normalized_center_off
    #[`Levi.ConePencil.no_invariant_line, `Levi.ConePencil.noninflection_near] avoid

  -- The refined obstruction assembles the coefficient from roots and
  -- local metrics. It has no input coefficient or decomposition of its limits.
  let independent := avoid ++ #[`Levi.ConePencil.no_cone_pencil]
  let centered := #[`Levi.ConePencil.AtCenter.finite_multiple,
    `Levi.ConePencil.Distinguished.data_of_roots, `Levi.ConePencil.AtCenter.exact_finite_roots,
    `Levi.ConePencil.normal_form, `Levi.ConePencil.ContactGeometry.thin,
    `Levi.ConePencil.RegularCut.compare, `Levi.ConePencil.ChartTransition.moving_corrected,
    `Levi.ConePencil.Degeneration.has_limit, `Levi.ConePencil.InteriorChart.limit,
    `Levi.ConePencil.BoundaryContact.disk_limit, `Levi.ConePencil.AtCenter.limit_of_disks]
  let assembled := chambers ++ (critical.extract 1 critical.size) ++ residue ++
    (stokes.extract 1 stokes.size) ++ centered
  checkRoute `Levi.ConePencil.no_pencil_atlas assembled independent
  let selection := #[`Levi.ConePencil.select_center, `Levi.ConePencil.no_invariant_line,
    `Levi.ConePencil.plaqueInflection_nonzero, `Levi.ConePencil.countable_zero_curves,
    `Levi.ConePencil.conormal_lines_null, `Levi.ConePencil.RealBoxes.straighten]
  let metrics := #[`Levi.ConePencil.GenericCenter.construct_pencil,
    `Levi.ConePencil.PencilSides.charts, `Levi.ConePencil.RealBoxes.affine_straightening,
    `Levi.ConePencil.StraightBoundary.solve_all, `Levi.ConePencil.arclength_straightening,
    `Levi.ConePencil.ConeCollar.solve_unconditional, `Levi.ConePencil.PlanarPoisson.perron,
    `Levi.ConePencil.harmonic_disk, `Levi.ConePencil.ConeCollar.regular_exhaustion,
    `Levi.ConePencil.ConeCollar.solve_of_poisson]
  let changes := #[`Levi.ConePencil.SolvedPencil.curvature, `Levi.ConePencil.omitted_transition,
    `Levi.ConePencil.CutCharts.degree, `Levi.ConePencil.MetricFamily.RawPiece.toBounded]
  checkRoute `Levi.ConePencil.cone_pencil_nonexistence
    (assembled ++ selection ++ metrics ++ changes) independent
  checkRoute `Levi.ConePencil.MetricFamily.ChamberData.interior
    #[`Levi.ConePencil.ChamberBounds.mixed_regular, `Levi.ConePencil.QuotientBounds.jets]
    independent
  let fixedCharts := #[`Levi.ConePencil.SolvedPencil.OrdinaryEstimates.cuts,
    `Levi.ConePencil.SolvedPencil.local_smooth, `Levi.ConePencil.SolvedPencil.local_equation,
    `Levi.ConePencil.omitted_switch, `Levi.ConePencil.StraightBoundary.sliced,
    `Levi.ConePencil.FiberSolution.distance_limit]
  checkRoute `Levi.ConePencil.cone_metric_criterion
    (assembled ++ selection ++ metrics ++ changes ++ fixedCharts)
    (independent.push `Levi.ConePencil.cone_pencil_nonexistence)

  -- This route uses the estimates proved on the selected pencil. At
  -- infinity it needs only a gradient bound on the punctured base.
  let ordinary := #[`Levi.ConePencil.RealBoxes.leaf_motion,
    `Levi.ConePencil.SolvedPencil.motion_curvature, `Levi.ConePencil.SolvedPencil.motion_trace,
    `Levi.ConePencil.CollarMotion.quotient_error, `Levi.ConePencil.HeightRegions.match_lower,
    `Levi.ConePencil.HeightRegions.match_upper, `Levi.ConePencil.HeightRegions.Pair.estimates,
    `Levi.ConePencil.InteriorQuotient.moving_of_trace, `Levi.ConePencil.secant_residual,
    `Levi.ConePencil.CollarMotion.variation_order, `Levi.ConePencil.SolvedPencil.regularity,
    `Levi.ConePencil.SolvedPencil.ordinary_estimates]
  let limits := #[`Levi.ConePencil.GenericCenter.degeneration, `Levi.ConePencil.RealBoxes.fiberControl,
    `Levi.ConePencil.MorseChart.boundary_contact, `Levi.ConePencil.SolvedPencil.residue,
    `Levi.ConePencil.SolvedPencil.no_estimates_of_sides, `Levi.ConePencil.no_positive_residue]
  let pencil := chambers ++ (critical.extract 1 critical.size) ++
    residue ++ (stokes.extract 1 stokes.size) ++
    (centered.extract 0 1) ++ (centered.extract 2 centered.size) ++
    selection ++ metrics ++ changes ++ fixedCharts ++ ordinary ++ limits
  let avoidCriteria := #[`Levi.ConePencil.cone_pencil_nonexistence,
    `Levi.ConePencil.cone_metric_criterion, `Levi.ConePencil.metric_estimates_obstruction,
    `Levi.ConePencil.no_pencil_atlas, `Levi.ConePencil.SolvedPencil.Estimates,
    `Levi.ConePencil.Distinguished.data_of_roots]
  let invariant := #[`Levi.ConePencil.cone_metric_nonexistence,
    `Levi.CP2.SmoothLeviFlat.pencilSides, `Levi.ConePencil.AnalyticLeviFlat.boxes,
    `Levi.ConePencil.RealBoxes.regular]
  checkRoute `Levi.ConePencil.no_invariant_analytic (pencil ++ invariant)
    (independent ++ avoidCriteria ++ #[`Levi.CP2.SmoothLeviFlat.pencil_extension, `Levi.CP2.SmoothLeviFlat.collar])
  checkRoute `Levi.ConePencil.no_analytic_levi_flat
    (invariant ++ #[`Levi.ConePencil.no_invariant_analytic, `Levi.CP2.SmoothLeviFlat.collar, slope,
      `Levi.CP2.SmoothLeviFlat.pencil_extension, `Levi.ConePencil.SolvedPencil.residue])
    ((independent.filter fun n => n != collar && n != slope) ++ avoidCriteria)

  let hypersurfaceInput := #[`Levi.ConePencil.AnalyticHypersurface.regular_compact,
    `Levi.ConePencil.real_surface_extension, `Levi.ConePencil.real_surface_patch,
    `Levi.ConePencil.defining_tangent, `Levi.ConePencil.regular_from_surface,
    `Levi.ConePencil.real_bidisc_identity, `Levi.CP2.scalar_zero_accumulates,
    `Levi.ConePencil.AnalyticHypersurface.submersion_of_atlas,
    `Levi.ConePencil.straighten_real_curve, `Levi.ConePencil.SubmersionLeviFlat.analytic,
    `Levi.ConePencil.saturated_tangency, `Levi.ConePencil.no_invariant_analytic]
  checkRoute `Levi.ConePencil.no_invariant_hypersurface (hypersurfaceInput ++ pencil ++ invariant)
    (independent ++ avoidCriteria ++ #[`Levi.CP2.SmoothLeviFlat.pencil_extension,
      `Levi.CP2.SmoothLeviFlat.collar, `Levi.ConePencil.no_analytic_levi_flat])
  checkRoute `Levi.ConePencil.no_real_analytic_levi_flat
    #[`Levi.ConePencil.no_invariant_hypersurface, `Levi.CP2.SmoothLeviFlat.pencil_extension,
      `Levi.CP2.SmoothLeviFlat.collar, slope, `Levi.ConePencil.SolvedPencil.residue]
    ((independent.filter fun n => n != collar && n != slope) ++ avoidCriteria)
