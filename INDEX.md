# CP² formalization — module and theorem index

[Getting started](README.md) · [Main signatures](reports/Signatures.txt) · [Axiom audit](reports/Verification.txt)

The 629 modules in `Levi/` contain 84,059 lines and 4,260 explicit theorem and lemma declarations, of which 995 are private. Names appear as written at their declaration sites.

## Main modules

Counts include distinct transitive imports within this project and exclude the module itself and external libraries.

| Module | Project dependencies |
|---|---:|
| [ManuscriptConclusion](Levi/ManuscriptConclusion.lean) | 459 |
| [ManuscriptFlow](Levi/ManuscriptFlow.lean) | 390 |
| [ManuscriptLocal](Levi/ManuscriptLocal.lean) | 428 |
| [ManuscriptSmooth](Levi/ManuscriptSmooth.lean) | 448 |
| [RealPlaque](Levi/RealPlaque.lean) | 30 |
| [HolomorphicCollar](Levi/HolomorphicCollar.lean) | 129 |
| [RationalSlope](Levi/RationalSlope.lean) | 118 |
| [ExtensionCriteria](Levi/ExtensionCriteria.lean) | 89 |
| [ProjectiveTools](Levi/ProjectiveTools.lean) | 7 |
| [PencilTheorem](Levi/PencilTheorem.lean) | 589 |
| [PencilSurfaceRegular](Levi/PencilSurfaceRegular.lean) | 450 |
| [PencilAnalyticSlice](Levi/PencilAnalyticSlice.lean) | 87 |
| [PencilAnalyticConclusion](Levi/PencilAnalyticConclusion.lean) | 568 |
| [PencilFinal](Levi/PencilFinal.lean) | 507 |
| [PencilOrdinaryLimits](Levi/PencilOrdinaryLimits.lean) | 502 |
| [PencilTwoRegions](Levi/PencilTwoRegions.lean) | 173 |
| [PencilCommonTrace](Levi/PencilCommonTrace.lean) | 224 |
| [PencilCriticalAssembly](Levi/PencilCriticalAssembly.lean) | 486 |
| [PencilExceptionalMetric](Levi/PencilExceptionalMetric.lean) | 473 |
| [PencilSurvivorSeparation](Levi/PencilSurvivorSeparation.lean) | 447 |
| [PencilCriterion](Levi/PencilCriterion.lean) | 470 |
| [PencilParametric](Levi/PencilParametric.lean) | 469 |
| [PencilConstruction](Levi/PencilConstruction.lean) | 462 |
| [PencilAssembly](Levi/PencilAssembly.lean) | 240 |
| [PencilSolved](Levi/PencilSolved.lean) | 460 |
| [PencilSelection](Levi/PencilSelection.lean) | 440 |
| [PencilReference](Levi/PencilReference.lean) | 217 |
| [PencilDensity](Levi/PencilDensity.lean) | 219 |
| [PencilChamber](Levi/PencilChamber.lean) | 226 |
| [PencilCuts](Levi/PencilCuts.lean) | 243 |
| [PencilCritical](Levi/PencilCritical.lean) | 233 |
| [PencilCenterGluing](Levi/PencilCenterGluing.lean) | 43 |
| [PencilConclusion](Levi/PencilConclusion.lean) | 209 |
| [PencilGeometry](Levi/PencilGeometry.lean) | 17 |
| [PencilIteration](Levi/PencilIteration.lean) | 10 |
| [PencilFiber](Levi/PencilFiber.lean) | 15 |
| [PencilTrace](Levi/PencilTrace.lean) | 1 |
| [PencilBoundary](Levi/PencilBoundary.lean) | 194 |
| [PencilStokes](Levi/PencilStokes.lean) | 5 |

## [AdaptedFrame](Levi/AdaptedFrame.lean) — Holomorphic slope frames from smooth patches

Direct project dependencies: [AdaptedGraph](Levi/AdaptedGraph.lean), [AffineConormal](Levi/AffineConormal.lean)

`velocity_ne` · `dualLift_ne` · `dualLift_diff` · `velocity_deriv` · `conormal_eq` · `read_slope` · `framed_at` · `SmoothLeviFlat.framed`

## [AdaptedGraph](Levi/AdaptedGraph.lean) — Local preparation in §7.1 in the projective plane

Direct project dependencies: [PlaqueProjection](Levi/PlaqueProjection.lean)

`down_diff` · `up_diff` · `adjusted_forward` · `adjusted_inverse` · `adjusted_source` · `adjusted_center` · `adjusted_inside` · `graphView_covers` · `graph_at` · `SmoothLeviFlat.local_graph`

## [Affine](Levi/Affine.lean) — Standard complex charts on the projective plane

Direct project dependencies: [Projective](Levi/Projective.lean)

`continuous_project` · `project_quotient` · `lift_mk` · `lift_self` · `lift_ne` · `mk_lift` · `continuous_entry` · `continuousAt_lift` · `rep_self` · `rep_first` · `rep_second` · `rep_ne` · `rep_lift` · `rep_coord_analytic` · `rep_analytic` · `continuous_rep` · `chart_cover` · `chart_mem_iff` · `chart_mk` · `chart_transition`

## [AffineConormal](Levi/AffineConormal.lean) — Affine tangent vectors as points of the dual projective plane

Direct project dependencies: [RealConormal](Levi/RealConormal.lean), [Neighborhood](Levi/Neighborhood.lean)

`con_base` · `con_first` · `con_second` · `con_ne` · `con_incident` · `con_unique` · `con_diff` · `chart_point_diff`

## [AffineFlux](Levi/AffineFlux.lean) — Vanishing of the total coordinate divergence

Direct project dependencies: [CofactorFlux](Levi/CofactorFlux.lean)

`divFlux_integral_zero`

## [AffineIntegral](Levi/AffineIntegral.lean) — Affine change of variables for projective integrals

Direct project dependencies: [ChartMeasure](Levi/ChartMeasure.lean), [ConeCofactor](Levi/ConeCofactor.lean)

`affine_measure` · `affine_integral` · `affine_compact`

## [AffineMean](Levi/AffineMean.lean) — Vanishing mean for a scalar supported in a single affine chart

Direct project dependencies: [AffineIntegral](Levi/AffineIntegral.lean), [AffineSymbol](Levi/AffineSymbol.lean), [AffineFlux](Levi/AffineFlux.lean), [FSBackground](Levi/FSBackground.lean)

`affine_lap_mean`

## [AffineSymbol](Levi/AffineSymbol.lean) — The Fubini–Study symbol in a standard affine chart

Direct project dependencies: [FSDivergence](Levi/FSDivergence.lean)

`affine_lift` · `rep_fderiv` · `delta_rep` · `weight_rep` · `volumeW_rep` · `affine_symbol_smooth` · `affine_pull` · `affine_div`

## [AlgebraicLeaf](Levi/AlgebraicLeaf.lean) — An algebraic equation for a hypothetical exceptional set

Direct project dependencies: [ProjectiveLocus](Levi/ProjectiveLocus.lean), [Bezout](Levi/Bezout.lean), [Darboux](Levi/Darboux.lean)

`Presents.darboux_of_irreducible` · `Presents.descend`

## [AlgebraicObstruction](Levi/AlgebraicObstruction.lean) — The invariant algebraic curve case in the complex projective plane

Direct project dependencies: [AlgebraicLeaf](Levi/AlgebraicLeaf.lean), [Least](Levi/Least.lean), [LowDegree](Levi/LowDegree.lean)

`Presents.dense_cone` · `Presents.no_compact_leaf` · `Presents.curve_contradiction` · `Presents.no_exceptional_of_curve` · `Presents.closure_of_curve` · `Presents.no_levi_flat_of_curve` · `Presents.curve_of_darboux` · `Presents.closure_of_darboux` · `Presents.remaining` · `Presents.closure_iff`

## [Algebraicity](Levi/Algebraicity.lean) — Algebraic containment by a finite cover of holomorphic discs

Direct project dependencies: [Projective](Levi/Projective.lean)

`shift_hol` · `shift_factor` · `half_bound` · `kill_jets` · `lag_diag` · `lag_off` · `lag_hom` · `lag_analytic` · `basis_analytic` · `basis_hol` · `sum_analytic` · `basis_hom` · `grid_nonzero` · `compare_unit` · `vanish` · `algebraic`

## [Annuli](Levi/Annuli.lean) — Infinite transverse area from the twice-punctured plane comparison

`largest_hole` (private) · `two_puncture_ball` · `positive_model_min` (private) · `normalized_mem` (private) · `infinite_area_of_two_punctures` · `bloch_center` (private) · `bloch_boundary` (private) · `bloch_bound`

## [Applications](Levi/Applications.lean) — Conditional conclusions, Parts III–VI

Direct project dependencies: [Minimal](Levi/Minimal.lean), [Chern](Levi/Chern.lean), [Barrier](Levi/Barrier.lean)

`Collar.nonpos` · `degree_obstruction` · `isotropic_zero` · `displaced_zero` · `flat_impossible` · `RankOne.singular` · `RankOne.no_compact` · `no_exceptional` · `closure_intersects` · `degree_closure` · `no_regular_compact` · `propagate`

## [ApproxBarriers](Levi/ApproxBarriers.lean) — Barriers from uniform approximation of the Poisson equation

Direct project dependencies: [LowerBarrier](Levi/LowerBarrier.lean)

`PoissonSolver.approx` · `lower_barrier_approx` · `upper_barrier_approx` · `paired_barriers_approx`

## [ApproxMean](Levi/ApproxMean.lean) — Controlling the constant residual of a Poisson approximation

Direct project dependencies: [ApproxBarriers](Levi/ApproxBarriers.lean), [FSMean](Levi/FSMean.lean)

`lap_sub_const` · `approx_mean`

## [Background](Levi/Background.lean) — Geometric inputs for the reference metric

Direct project dependencies: [ReferenceMetric](Levi/ReferenceMetric.lean), [FrameChange](Levi/FrameChange.lean), [PartitionGerm](Levi/PartitionGerm.lean)

`sum` · `log_change` · `Q_eq` · `cont_E`

## [BaireDisc](Levi/BaireDisc.lean) — Countable polynomial covers of holomorphic discs

Direct project dependencies: [Polarization](Levi/Polarization.lean)

`real_analytic_along_disc` · `baire_disc`

## [Barrier](Levi/Barrier.lean) — Comparison and cutoff estimates for the correcting equation

`potential_formula` · `boundary_error` · `scaled_potential_lower` · `radial_derivatives` · `compare` · `squeeze_solution` · `poisson_bound` · `exp_drop` · `radial_signs` · `radial_bound` · `exp_small` · `scaled_mul` · `scaled_exp` · `transition_bound` · `on_ball_power` · `rescale_gradient` · `energy_estimate` · `tendsto_energy`

## [Bezout](Levi/Bezout.lean) — A finite-intersection criterion on the projective plane

Direct project dependencies: [Interpolation](Levi/Interpolation.lean), [Elimination](Levi/Elimination.lean)

`finite_common_zeros` · `HasDiscs.principal`

## [Bidisk](Levi/Bidisk.lean) — From a uniform majorant to a holomorphic slope on a bidisk

Direct project dependencies: [Jets](Levi/Jets.lean)

`inner_cauchy` · `holomorphic_sum` · `slopeSum_holomorphic`

## [BoundedUniformization](Levi/BoundedUniformization.lean) — Bounded open plane targets

Direct project dependencies: [Uniformization](Levi/Uniformization.lean), [DiskCurvature](Levi/DiskCurvature.lean)

`uniformizedAt_of_bounded` · `log_density_of_bounded`

## [BoxComparison](Levi/BoxComparison.lean) — Local comparisons on a pair of genuine flow boxes

Direct project dependencies: [IntersectionGradient](Levi/IntersectionGradient.lean), [PlaneEnergy](Levi/PlaneEnergy.lean), [TransverseChanges](Levi/TransverseChanges.lean), [DiskCurvature](Levi/DiskCurvature.lean)

`box_center` · `common_open` · `center_mem` · `log_zero` · `equation` · `budget_nonneg` · `energy` · `energy_prod` · `gradient_zero` · `estimates`

## [BoxCutoffs](Levi/BoxCutoffs.lean) — Transverse cutoffs in the product coordinates of Proposition 5.2

Direct project dependencies: [CompleteCutoff](Levi/CompleteCutoff.lean), [PlaqueLimit](Levi/PlaqueLimit.lean)

`locallyLipschitz_ae_diff` · `box_cutoffs`

## [BoxEnergyTransfer](Levi/BoxEnergyTransfer.lean) — Pulling complement energies into a flow box

Direct project dependencies: [BoxSmooth](Levi/BoxSmooth.lean), [TransverseChanges](Levi/TransverseChanges.lean)

`Presents.inverse_box_injective` · `Presents.boxJac_pos` · `Presents.pull_comparison` · `Presents.pull_integrable`

## [BoxGluedEnergy](Levi/BoxGluedEnergy.lean) — The weighted logarithmic correction on a common sub-box

Direct project dependencies: [BoxComparison](Levi/BoxComparison.lean), [GluedEnergy](Levi/GluedEnergy.lean)

`correction_zero` · `correction_energy` · `local_correction_energy` · `correction_leaf_zero` · `term_bound` (private) · `correction_gradient_zero`

## [BoxMetric](Levi/BoxMetric.lean) — Comparison of the projector distance with smooth coordinates

Direct project dependencies: [BoxSmooth](Levi/BoxSmooth.lean)

`chart_projector_smooth` · `chart_symm_lip` · `extendChart_smooth` (private) · `lipschitz_near_of_chart` · `Presents.transverse_lip`

## [BoxPartition](Levi/BoxPartition.lean) — Finite smooth partitions on the flow boxes of the projective plane

Direct project dependencies: [Source](Levi/Source.lean)

`boxPartition_of_cover` · `exists_boxPartition_regular` · `exists_boxPartition` · `localize` · `smooth_average` · `local_average_sub` · `tendsto_average_sub`

## [BoxSmooth](Levi/BoxSmooth.lean) — Smooth projective flow-box coordinates

Direct project dependencies: [LocalGluing](Levi/LocalGluing.lean), [SourceVolume](Levi/SourceVolume.lean)

`plane_equiv` (private) · `select_projection` (private) · `slice_parameter` (private) · `analytic_along_slice` (private) · `analytic_inverse_of_vertical` · `Presents.forward_box_analytic` · `Presents.smooth_box` · `Presents.smooth_transverse` · `Presents.smooth_pull` · `Presents.weight_pull_box` · `Presents.weight_smooth`

## [BoxVolume](Levi/BoxVolume.lean) — Volume comparison for the coordinates of a regular flow box

Direct project dependencies: [ChartMeasure](Levi/ChartMeasure.lean)

`measurable_local_preimage` (private) · `Presents.box_analytic` · `Presents.boxJac_cont` · `Presents.box_mass` · `Presents.box_volume_upper`

## [BudgetVolume](Levi/BudgetVolume.lean) — Integrability on a projective flow-box overlap

Direct project dependencies: [SourceVolume](Levi/SourceVolume.lean), [Transfer](Levi/Transfer.lean), [BoxComparison](Levi/BoxComparison.lean)

`Transition.local_budget`

## [BundleAffineD](Levi/BundleAffineD.lean) — The exterior derivative in an affine patch

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [AffineSymbol](Levi/AffineSymbol.lean)

`rep_axis₁` · `rep_axis₂` · `coordDiv_eq` · `dThree_weight` · `coordDiv_weight`

## [BundleAffineIBP](Levi/BundleAffineIBP.lean) — Integration by parts with a Lipschitz cutoff in an affine chart

Direct project dependencies: [BundleAffineD](Levi/BundleAffineD.lean), [BundleSlope](Levi/BundleSlope.lean), [ClassicalPlaque](Levi/ClassicalPlaque.lean)

`single_term` (private) · `four_terms` (private) · `affine_ibp`

## [BundleAlt](Levi/BundleAlt.lean) — Alternation of the curvature square and cutoff flux

Direct project dependencies: [BundleContract](Levi/BundleContract.lean)

`topAlt_square` · `triAlt_cs` · `triAlt_psi` · `triAlt_xi` · `TriAlt.flux_alt` · `topAlt_flux` · `contract_rescale`

## [BundleAxis](Levi/BundleAxis.lean) — Trace of the scalar curvature on the coordinate axes

Direct project dependencies: [BundleDensity](Levi/BundleDensity.lean), [FlatCalculus](Levi/FlatCalculus.lean)

`dOne_dc_axis` · `trace_dc`

## [BundleBasic](Levi/BundleBasic.lean) — Basic forms on the punctured cone

Direct project dependencies: [BundleCombine](Levi/BundleCombine.lean), [BundleWedge](Levi/BundleWedge.lean)

`combine_basic` · `Basic.smul` · `Basic.pull_rescale` · `rep_rotate_scale` · `Basic.chartForm_rotate` · `Basic.compatible`

## [BundleCancel](Levi/BundleCancel.lean) — Cancellation in the primitive near the exceptional set

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundleTorsion](Levi/BundleTorsion.lean)

`reference_factor` · `reference_dOne_factor` · `star_sub_reference` · `cs_common_factor` · `xi_cancel` · `cancellation_at` · `cancellation_near`

## [BundleCombine](Levi/BundleCombine.lean) — Descent of the averaged plaque differential

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean), [BundlePull](Levi/BundlePull.lean)

`point_scale` · `box_scale` · `box_radial` · `eta_smooth_infty` · `combine_equivariant_on` · `combine_equivariant` · `combine_radial` · `combine_smooth_off` · `combine_smooth`

## [BundleComparison](Levi/BundleComparison.lean) — Comparing the global form with its local representative

Direct project dependencies: [BundleNorm](Levi/BundleNorm.lean), [BundlePull](Levi/BundlePull.lean)

`factor_cont` (private) · `pull_cost` (private) · `pull_comparison`

## [BundleContinuity](Levi/BundleContinuity.lean) — Descent and continuity of the curvature density

Direct project dependencies: [BundleDensity](Levi/BundleDensity.lean), [BundleTrace](Levi/BundleTrace.lean), [BundleSign](Levi/BundleSign.lean), [BundleCombine](Levi/BundleCombine.lean)

`beta_regular` · `beta_hom` · `dbeta_hom` · `pot_reg` · `pot_scale` · `dc_tangent` (private) · `pot_exp_scale` · `defect_hom` · `torsion_hom` · `square_scale` (private) · `densityAt_eq` · `dOne_cont_at` (private) · `densityAt_continuousAt` · `density_continuousOn`

## [BundleContract](Levi/BundleContract.lean) — Contracting a horizontal top form in affine projective coordinates

Direct project dependencies: [BundleXi](Levi/BundleXi.lean)

`pairs` · `repeat12` · `add2` · `smul2` · `scale` · `kill` (private) · `shift` (private) · `cyclic_sum` (private) · `contract_chart`

## [BundleCost](Levi/BundleCost.lean) — A pointwise upper bound for the absolute curvature density

Direct project dependencies: [BundleEnergy](Levi/BundleEnergy.lean)

`torsion_cost` · `cost_control`

## [BundleDC](Levi/BundleDC.lean) — Twice the holomorphic differential of a real scalar

Direct project dependencies: [BundlePull](Levi/BundlePull.lean)

`dc_apply` · `dc_smul` · `dc_pull` · `dc_smooth` · `dc_add` · `dc_sub` · `dc_germ`

## [BundleDefs](Levi/BundleDefs.lean) — Complex-valued one-forms in real coordinates

Direct project dependencies: [ManuscriptFS](Levi/ManuscriptFS.lean)

## [BundleDensity](Levi/BundleDensity.lean) — Curvature defect and the density on the punctured cone

Direct project dependencies: [BundleRegular](Levi/BundleRegular.lean)

`beta_eval` · `beta_eps` · `beta_smul`

## [BundleDet](Levi/BundleDet.lean) — The oriented Jacobian of a wedge of two two-forms

Direct project dependencies: [BundleWedge](Levi/BundleWedge.lean)

`wedge_repeat` (private) · `alt_comp` (private) · `linear_wedge` · `rotate_wedge`

## [BundleEnergy](Levi/BundleEnergy.lean) — Coercivity for the trace-free curvature defect

Direct project dependencies: [BundleSign](Levi/BundleSign.lean)

`norm_eps` · `product_error` (private) · `planeSquare_error` · `planeSquare_sum` · `energy_control`

## [BundleEstimate](Levi/BundleEstimate.lean) — Control of the combined density and primitive in Lemma 6.1

Direct project dependencies: [BundleNear](Levi/BundleNear.lean), [BundleXiCost](Levi/BundleXiCost.lean), [BundleContinuity](Levi/BundleContinuity.lean), [BundleCancel](Levi/BundleCancel.lean), [BundlePsi](Levi/BundlePsi.lean), [BundleTransgression](Levi/BundleTransgression.lean)

`totalXi_smooth` · `liftCost_integrable` · `integrable_majorant` · `density_integrable` · `xi_near`

## [BundleExact](Levi/BundleExact.lean) — The density identity in an affine chart

Direct project dependencies: [BundleTransgression](Levi/BundleTransgression.lean), [BundlePsi](Levi/BundlePsi.lean), [BundleAlt](Levi/BundleAlt.lean), [BundleXiBasic](Levi/BundleXiBasic.lean), [BundleAffineD](Levi/BundleAffineD.lean), [BundleNear](Levi/BundleNear.lean)

`triAlt_deriv` (private) · `topAlt_dThree` · `densityForm_alt` · `densityForm_contract` · `densityForm_radial` · `densityForm_sample` · `reference_sample` · `exact_chart`

## [BundleFlux](Levi/BundleFlux.lean) — The cutoff flux in projective coordinates

Direct project dependencies: [BundleEstimate](Levi/BundleEstimate.lean), [BundleXiBasic](Levi/BundleXiBasic.lean), [BundleAlt](Levi/BundleAlt.lean)

`scalar_scale` · `scalar_radial` · `flux_point` · `flux_chart` · `flux_sum` · `flux_cont`

## [BundleGauge](Levi/BundleGauge.lean) — Compatibility of the canonical curvature

Direct project dependencies: [BundleRegular](Levi/BundleRegular.lean)

`dc_re` · `dc_log_norm` · `dOne_dc_log_norm` · `dOne_dc_germ` · `dOne_dc_add_mul` · `dOne_dc_add_log_norm` · `rep_rotate` · `model_rotate` · `logFrame_curvature` · `chartForm_canonical` · `canonical_compatible`

## [BundleGlobal](Levi/BundleGlobal.lean) — Stokes on projective space and the integral in (6.5)

Direct project dependencies: [BundleBasic](Levi/BundleBasic.lean), [BundleStokes](Levi/BundleStokes.lean), [BundleGlued](Levi/BundleGlued.lean), [BundleSquare](Levi/BundleSquare.lean), [BundleGauge](Levi/BundleGauge.lean), [BundlePairing](Levi/BundlePairing.lean), [FSMass](Levi/FSMass.lean)

`split_top` (private) · `global_stokes` · `chern_square`

## [BundleGlue](Levi/BundleGlue.lean) — Gluing leaf covectors by averaging splittings

Direct project dependencies: [BundleTransition](Levi/BundleTransition.lean), [BundleOverlap](Levi/BundleOverlap.lean)

`transport_pull` · `combine_eq`

## [BundleGlued](Levi/BundleGlued.lean) — Gluing the coefficient of a wedge of two exterior derivatives

Direct project dependencies: [BundleWedge](Levi/BundleWedge.lean), [BundleDet](Levi/BundleDet.lean), [BundleRegular](Levi/BundleRegular.lean)

`dOne_continuous` (private) · `wedge_continuous` (private) · `topPair_continuous` · `density_change` (private) · `chart_change` (private) · `dOne_skew` (private) · `coeff_step` (private) · `glued_exists`

## [BundleIntegral](Levi/BundleIntegral.lean) — Stokes for the combined primitive on the complement, and equation (6.9)

Direct project dependencies: [BundleLocalize](Levi/BundleLocalize.lean), [BundleMajorant](Levi/BundleMajorant.lean)

`continuous_integrand` · `part_limit` · `cutoff_limit` · `equation_6_9` · `no_witness`

## [BundleLeaf](Levi/BundleLeaf.lean) — Agreement of the intrinsic leaf covectors on overlapping boxes

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean)

`leaf_of_shift` · `local_shift` · `background_agree` · `leaf_agree`

## [BundleLift](Levi/BundleLift.lean) — The global lift and both estimates in equation (6.6)

Direct project dependencies: [BundleGlue](Levi/BundleGlue.lean), [BundleComparison](Levi/BundleComparison.lean), [BundleLeaf](Levi/BundleLeaf.lean), [BundleCombine](Levi/BundleCombine.lean)

`lifted_smooth` · `lifted_local` · `lifted_bounds` · `global_6_6`

## [BundleLimit](Levi/BundleLimit.lean) — Passing from compact supports to the complement

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [AffineIntegral](Levi/AffineIntegral.lean)

`cut_identity` · `cut_contradiction` · `affine_cost`

## [BundleLocalize](Levi/BundleLocalize.lean) — The derivative of a localized primitive and finite additivity

Direct project dependencies: [BundleExact](Levi/BundleExact.lean), [BundleFlux](Levi/BundleFlux.lean), [BundleEstimate](Levi/BundleEstimate.lean), [BundlePatch](Levi/BundlePatch.lean)

`part_div` · `part_smooth` · `sum_limit`

## [BundleMajorant](Levi/BundleMajorant.lean) — A common majorant on compact parts of an affine chart

Direct project dependencies: [BundleEstimate](Levi/BundleEstimate.lean), [BundleAffineIBP](Levi/BundleAffineIBP.lean)

`norm_direction` · `core_bound` (private) · `chart_inverse_bound` (private) · `patch_majorant`

## [BundleNear](Levi/BundleNear.lean) — Controlling the true curvature defect and density near K

Direct project dependencies: [BundleCost](Levi/BundleCost.lean), [BundleTorsion](Levi/BundleTorsion.lean), [BundleSolution](Levi/BundleSolution.lean)

`defect_sq_zero` · `pot_smooth` · `defect_near` · `liftCost_nn` · `density_near`

## [BundleNorm](Levi/BundleNorm.lean) — Projective norms for a one-form and its exterior derivative

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean), [BundlePull](Levi/BundlePull.lean)

`norm_scale` (private) · `norm_scale₂` (private) · `dOne_smul` · `size_eq` · `dSize_eq` · `norm_one_cont` (private) · `by_descent` (private) · `size_cont` · `dOne_cont` (private) · `dSize_cont`

## [BundleOverlap](Levi/BundleOverlap.lean) — A smooth splitting in each flow box

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean)

`change_info` · `blend_smooth`

## [BundlePairing](Levi/BundlePairing.lean) — Subtraction of curvature forms and the induced pairing

Direct project dependencies: [BundleRegular](Levi/BundleRegular.lean)

`dOne_sub` · `chartForm_sub` · `smooth_sub` · `dOne_chartForm_sub` · `compatible_sub` · `top_sub_left` (private) · `pair_symm` (private) · `pair_sub_left` (private) · `glued_sub_square`

## [BundlePatch](Levi/BundlePatch.lean) — Vanishing of the cutoff integral on a single affine patch

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundleLimit](Levi/BundleLimit.lean), [BundleSlope](Levi/BundleSlope.lean), [BundleAffineIBP](Levi/BundleAffineIBP.lean)

`cut_product_continuous` · `cut_affine_integral` (private) · `patch_limit`

## [BundlePsi](Levi/BundlePsi.lean) — Differential of the torsion primitive

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundlePsiSquare](Levi/BundlePsiSquare.lean)

`beta_holomorphic` · `beta_smooth` · `eval_diff` (private) · `torsion_skew` · `torsion_J` · `d_smooth` (private) · `torsion_smooth` · `exp_smooth` (private) · `bar_smooth` (private) · `psi_smooth` · `dual_diff` (private) · `dual_deriv` (private) · `d_dual` (private) · `torsion_deriv` (private) · `d_torsion` (private) · `alt_deriv` (private) · `dThree_alt` (private) · `cancel_connection` (private) · `psi_exterior` · `psi_derivative`

## [BundlePsiSquare](Levi/BundlePsiSquare.lean) — The decomposable correction and the torsion square

Direct project dependencies: [BundleXi](Levi/BundleXi.lean)

`quad_correction` (private) · `quad_torsion` (private) · `psi_square`

## [BundlePull](Levi/BundlePull.lean) — Exterior derivative of a pulled-back complex covector

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean)

`dOne_germ` · `pull_smooth` · `pull_le` · `dOne_pull` · `dOne_pull_le`

## [BundleRadial](Levi/BundleRadial.lean) — Radial components on the punctured cone

Direct project dependencies: [BundleContinuity](Levi/BundleContinuity.lean)

`radial_formula` (private) · `dOne_radial` · `potential_radial` · `beta_radial` · `torsion_radial`

## [BundleReference](Levi/BundleReference.lean) — An adapted reference connection and the two statements of (6.5)

Direct project dependencies: [BundleGlobal](Levi/BundleGlobal.lean), [BundleLift](Levi/BundleLift.lean), [BundleVertical](Levi/BundleVertical.lean)

`baseLog_smooth` · `shift_basic` · `reference_smooth` · `reference_local` · `reference_vertical` · `reference_null` · `reference_vanish` · `equation_6_5`

## [BundleRegular](Levi/BundleRegular.lean) — Regularity on the punctured cone and affine charts

Direct project dependencies: [BundleWedge](Levi/BundleWedge.lean)

`model_smooth` · `canonical_smooth` · `chartForm_smooth`

## [BundleSign](Levi/BundleSign.lean) — The pointwise sign of the curvature density

Direct project dependencies: [BundleDensity](Levi/BundleDensity.lean)

`dOne_dc_eval` · `defect_skew` · `defect_re_zero` · `defect_J` · `defect_J_left` · `planeSquare_eq` · `densityAt_nonpos`

## [BundleSlope](Levi/BundleSlope.lean) — Uniform control of the slopes of projective cutoffs

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BoxMetric](Levi/BoxMetric.lean), [BoxCutoffs](Levi/BoxCutoffs.lean)

`chart_lipschitz` · `chart_slope` · `diff_ae`

## [BundleSolution](Levi/BundleSolution.lean) — Vanishing trace and nonpositive density for the corrected metric

Direct project dependencies: [BundleTrace](Levi/BundleTrace.lean), [BundleSign](Levi/BundleSign.lean)

`correctedLog_smooth` · `mass_correctedLog` · `corrected_mass` · `trace_corrected` · `density_nonpos`

## [BundleSquare](Levi/BundleSquare.lean) — Curvature square of the logarithmic reference potential

Direct project dependencies: [BundleRegular](Levi/BundleRegular.lean), [AffineSymbol](Levi/AffineSymbol.lean)

`Q_ne` (private) · `ray_zero` (private) · `ray_deriv` (private) · `Q_deriv` (private) · `B_deriv` (private) · `model_diff` (private) · `model_rep` (private) · `form_rep` (private) · `form_deriv` (private) · `dOne_rep` (private) · `top_rep` (private) · `canonical_square`

## [BundleStar](Levi/BundleStar.lean) — Transverse factor in the curvature of the corrected connection

Direct project dependencies: [BundleLift](Levi/BundleLift.lean), [BundleVertical](Levi/BundleVertical.lean), [BundleDensity](Levi/BundleDensity.lean), [BundleGauge](Levi/BundleGauge.lean), [BundlePairing](Levi/BundlePairing.lean)

`box_beta` · `adapted_smooth` · `adapted_eta` · `star_form` · `star_point` · `adapted_curvature` · `star_at` · `star_near`

## [BundleStokes](Levi/BundleStokes.lean) — Compactly supported Stokes formula on an affine chart

Direct project dependencies: [BundleWedge](Levi/BundleWedge.lean)

`eval_deriv` (private) · `term_smooth` (private) · `term_deriv` (private) · `flux_expand` (private) · `exterior` (private) · `Vanishes.sub` (private) · `flux_integral` (private) · `wedge_integral` (private) · `affine_stokes`

## [BundleTorsion](Levi/BundleTorsion.lean) — Torsion in a transverse holomorphic frame

Direct project dependencies: [BundleGauge](Levi/BundleGauge.lean), [BundleDensity](Levi/BundleDensity.lean), [BundleStar](Levi/BundleStar.lean)

`frame_deriv` (private) · `transverse_frame` · `dOne_beta_frame` · `torsion_at` · `torsion_near`

## [BundleTrace](Levi/BundleTrace.lean) — The trace of the curvature defect

Direct project dependencies: [BundleDensity](Levi/BundleDensity.lean), [BundleAxis](Levi/BundleAxis.lean), [BundleGauge](Levi/BundleGauge.lean)

`correction_im` (private) · `trace_defect` · `potential_exp` · `weighted_mass` · `lap_potential` (private) · `trace_potential`

## [BundleTransgression](Levi/BundleTransgression.lean) — Exterior derivative of the combined primitive

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundlePairing](Levi/BundlePairing.lean)

`eval_deriv` (private) · `term_smooth` (private) · `term_deriv` (private) · `cs_smooth` · `cs_expand` (private) · `dThree_cs` · `trans_pair` (private) · `self_wedge` (private) · `dThree_linear` (private) · `xi_smooth` · `dThree_xi` · `xi_derivative`

## [BundleTransition](Levi/BundleTransition.lean) — Transporting the leaf covector between boxes

Direct project dependencies: [BundleDefs](Levi/BundleDefs.lean)

`eta_eval` · `eval_first` (private) · `transport_part` · `transport_one` · `box_derivative`

## [BundleVertical](Levi/BundleVertical.lean) — The transverse differential in a flow box

Direct project dependencies: [BundleTransition](Levi/BundleTransition.lean), [BundleWedge](Levi/BundleWedge.lean)

`vertical_eq` · `verticalCoeff_diff` · `vertical_diff` · `vertical_dOne` · `vertical_wedge`

## [BundleWedge](Levi/BundleWedge.lean) — Pairing exterior derivatives in the complex orientation

Direct project dependencies: [BundleDC](Levi/BundleDC.lean), [RotateJac](Levi/RotateJac.lean)

## [BundleXi](Levi/BundleXi.lean) — The combined primitive and its differential in homogeneous coordinates

Direct project dependencies: [BundleReference](Levi/BundleReference.lean), [BundleSolution](Levi/BundleSolution.lean)

## [BundleXiBasic](Levi/BundleXiBasic.lean) — Descent of the combined primitive

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundleContinuity](Levi/BundleContinuity.lean), [BundleRadial](Levi/BundleRadial.lean)

`torsion_scalar` (private) · `psi_scale` · `equiv_sub` (private) · `model_potential` (private) · `reference_equivariant` · `reference_scale` · `totalXi_scale` · `reference_value_radial` · `reference_radial` · `totalXi_radial`

## [BundleXiCost](Levi/BundleXiCost.lean) — Pointwise estimate of the combined primitive

Direct project dependencies: [BundleXi](Levi/BundleXi.lean), [BundleEnergy](Levi/BundleEnergy.lean)

`axis_bound` (private) · `defect_cost` · `alt_le` · `xi_cost`

## [BundleXiNorm](Levi/BundleXiNorm.lean) — Integrability of the weighted primitive (Lemma 6.1)

Direct project dependencies: [BundleAlt](Levi/BundleAlt.lean), [BundleEstimate](Levi/BundleEstimate.lean), [BundleXiBasic](Levi/BundleXiBasic.lean), [FlatCalculus](Levi/FlatCalculus.lean)

`axis_rotation` (private) · `component_scale` (private) · `xiSizeAt_scale` · `xiSize_eq` · `xiSize_continuousOn` · `unit_rep` (private) · `xiSize_bound` (private) · `xiSize_near` · `xi_integrable`

## [Caps](Levi/Caps.lean) — Circle bundles and caps (Part I, pp. 9–10 and Part II, pp. 2–5)

`cap_scaling_impossible` · `degrees` · `divides_normal` · `quotient_alternatives` · `square_alternatives` · `cap_alternatives` · `isotropic` · `rational_case` · `inertia` · `intersection_bound` · `signature_bound` · `parity_of_evaluations` · `signature_threshold` · `parity_small` · `parity_negative` · `circle_bundle` · `restriction_rank` · `nonisotropic_of_rank` · `primitive_of_nonisotropic` · `cover_ranks` · `tower_kernel` · `finite_fiber_exclusion` · `fiber_order`

## [ChartMeasure](Levi/ChartMeasure.lean) — Projective volume in a standard affine coordinate patch

Direct project dependencies: [RotateJac](Levi/RotateJac.lean), [Source](Levi/Source.lean)

`pack_preserving` · `chartDensity_pos` · `chartDensity_continuous` · `chartDensity_pack` · `chart_pack` · `chart_symm_cont` · `chartMass_zero` · `rotateDensity` (private) · `rotatePoint` (private) · `fst_ne_ae` (private) · `snd_ne_ae` (private) · `ChartMass.next` · `chartMass`

## [Chern](Levi/Chern.lean) — Integral inequalities, including the equality case

Direct project dependencies: [Forms](Levi/Forms.lean)

`nonpos_of_cw` · `half_energy` · `nonpos_by_approximation` · `density_integrable` · `cut_limit` · `flux_zero` · `integral_formula` · `nonpos` · `rigidity`

## [ClampedApprox](Levi/ClampedApprox.lean) — Semilinear approximation between two strict barriers

Direct project dependencies: [NonlinearApprox](Levi/NonlinearApprox.lean)

`clamp_dist` (private) · `clamped_regular` (private) · `clamped_approx`

## [ClassicalPlaque](Levi/ClassicalPlaque.lean) — Equation (5.2) in classical and weak form

Direct project dependencies: [PlaqueWeak](Levi/PlaqueWeak.lean), [LipschitzIntegral](Levi/LipschitzIntegral.lean)

`lip_component` · `pairing_eq_divergence` · `weak_of_divergence` · `flux_components` · `weak_of_equation`

## [ClearedSlope](Levi/ClearedSlope.lean) — Clearing the slope in §8

Direct project dependencies: [HomogeneousRatio](Levi/HomogeneousRatio.lean), [DenseDenominator](Levi/DenseDenominator.lean), [ReduceForm](Levi/ReduceForm.lean), [DirectionAgreement](Levi/DirectionAgreement.lean)

`clearedSlope_at` · `SlopeGerms.reduced`

## [Closest](Levi/Closest.lean) — Strict improvement at a closest pair

Direct project dependencies: [Hyperplane](Levi/Hyperplane.lean)

`dot_self` · `dot_conj` · `dot_smul_left` · `dot_smul_right` · `dot_sub_left` · `dot_sub_right` · `continuous_dot` · `dot_re_swap` · `weight_sub` · `expand` · `Q_smul` · `positive_near_diagonal` · `diff_dot` (private) · `diff_linearPart` · `no_matching_lead` · `no_matching_derivative`

## [ClosestPair](Levi/ClosestPair.lean) — Two compact sets carrying holomorphic discs in the projective plane

Direct project dependencies: [Closest](Levi/Closest.lean), [ProjectiveFoliation](Levi/ProjectiveFoliation.lean), [Ratio](Levi/Ratio.lean)

`lead` · `Lead.independent` · `match_vectors` · `Lead.realize` · `sphere_compact` · `normalize` · `sphere_nonempty` · `maximum` · `HasDiscs.intersects`

## [CoefficientGap](Levi/CoefficientGap.lean) — Necessary coefficient separation for counterexamples

Direct project dependencies: [PathCriterion](Levi/PathCriterion.lean)

`Form.linearPullback_inverse` · `excludes_iff_pullback` · `uniform_gap` · `counterexample_gap` · `excludes_of_limit`

## [CofactorDiv](Levi/CofactorDiv.lean) — Divergence of the holomorphic Cramer numerators

Direct project dependencies: [CofactorIdentities](Levi/CofactorIdentities.lean)

`col_mixed` · `wedge_fderiv` (private) · `first_cof` (private) · `second_cof` (private) · `minor0_wedge` (private) · `cof_div`

## [CofactorDrift](Levi/CofactorDrift.lean) — Cancellation of first-order terms in the cofactor formula

Direct project dependencies: [CofactorDiv](Levi/CofactorDiv.lean)

`scale_dir` (private) · `paired_inner` (private) · `scale_dir_complex` · `paired_cramer` (private) · `drift_cof` · `drift_cancel`

## [CofactorFlux](Levi/CofactorFlux.lean) — Divergence of the complex cofactor symbol

Direct project dependencies: [CofactorFluxReal](Levi/CofactorFluxReal.lean), [CofactorTrace](Levi/CofactorTrace.lean), [ConeSmooth](Levi/ConeSmooth.lean)

`acceleration_cancel` (private) · `eval_drift` (private) · `columnFlux_diff` (private) · `div_column` (private) · `symbol_eval` (private) · `div_symbol`

## [CofactorFluxReal](Levi/CofactorFluxReal.lean) — Divergence of a real rank-one flux

Direct project dependencies: [ConeCofactor](Levi/ConeCofactor.lean)

`div_times` (private) · `realFlux_diff` · `div_realFlux`

## [CofactorHessian](Levi/CofactorHessian.lean) — The complex Hessian in a holomorphic projective coordinate system

Direct project dependencies: [ConeCofactor](Levi/ConeCofactor.lean), [ConeJets](Levi/ConeJets.lean)

`curve_velocity` (private) · `curve_acceleration` (private) · `lap_curve` · `hessC_smul` · `symbol_line_deriv` · `lap_symbol`

## [CofactorIdentities](Levi/CofactorIdentities.lean) — Cofactor identities on a projective flow box

Direct project dependencies: [ConeCofactor](Levi/ConeCofactor.lean)

`det3_cramer` · `cramer` · `cof_sum` · `colX_analytic` · `colY_analytic` · `det3_analytic` · `cof_analytic` · `delta_analytic`

## [CofactorInverse](Levi/CofactorInverse.lean) — Inverse coordinates and positivity of the cofactor symbol

Direct project dependencies: [CofactorIdentities](Levi/CofactorIdentities.lean)

`lift_left` · `cof_image` · `minors_zero` (private) · `delta_ne` · `vanish_complex_smul` (private) · `symbol_pos`

## [CofactorLap](Levi/CofactorLap.lean) — The volume-weighted projective Laplacian

Direct project dependencies: [CofactorHessian](Levi/CofactorHessian.lean)

`weighted_lap`

## [CofactorSmooth](Levi/CofactorSmooth.lean) — Smoothness of the cofactor symbol and volume coefficient

Direct project dependencies: [CofactorIdentities](Levi/CofactorIdentities.lean), [ConeSmooth](Levi/ConeSmooth.lean)

`rankOne_smooth` (private) · `symbol_smooth` · `volumeW_smooth`

## [CofactorTrace](Levi/CofactorTrace.lean) — Real divergence of holomorphic vector fields on a flow box

Direct project dependencies: [ConeCofactor](Levi/ConeCofactor.lean)

`realDiv_eq` · `realDiv_I_eq`

## [Combined](Levi/Combined.lean) — The weighted primitive and the integrable density in §6

Direct project dependencies: [Integration](Levi/Integration.lean)

`ref_zero` · `cancellation` · `row_test` · `read_row` (private) · `norm_prod` (private) · `row_norm` (private) · `row_bound` · `energy_bound` · `form_bound` · `torsion_bound` · `density_bound` · `xi_bound` · `flux_bound` · `integrable` · `cut_integrable` (private) · `cut_limit` (private) · `flux_zero` · `integral_formula` · `nonpos`

## [CompactCurve](Levi/CompactCurve.lean) — Compact leaves are contained in projective algebraic curves

Direct project dependencies: [Algebraicity](Levi/Algebraicity.lean), [ProjectiveFoliation](Levi/ProjectiveFoliation.lean)

`LiftedBoxes.curveGerm` · `CurveGerm.patch` · `finite_disc_cover` · `LiftedBoxes.compactLeaf_algebraic`

## [CompatibleRadius](Levi/CompatibleRadius.lean) — From formal compatibility to bounds for the actual Taylor coefficients

Direct project dependencies: [JetCoefficient](Levi/JetCoefficient.lean), [JetRadius](Levi/JetRadius.lean)

`vertical_derivative_bound` · `slope_derivative_bound` · `FormalCharts.radius` · `FormalRecenter.bound`

## [Complement](Levi/Complement.lean) — A quantitative obstruction on the complement of a compact subset of ℂP²

Direct project dependencies: [FS](Levi/FS.lean), [Flux](Levi/Flux.lean)

`reference_positive` · `lower_bound` · `bound_exact` · `Approximation.impossible` · `energy_diverges` · `error_of_strips` · `cost_of_truncation` · `impossible_of_strips`

## [CompleteCutoff](Levi/CompleteCutoff.lean) — Lemma 5.1. Intrinsic compactly supported cutoffs

`interpolates_of_paths` · `proper_of_complete` · `profile_range` · `profile_one` · `profile_zero` · `profile_lipschitz` · `cutoff_lipschitz` · `cutoff_continuous` · `cutoff_range` · `cutoff_eventually` · `cutoff_compact` · `exists_cutoffs` · `exists_on_complete` · `ae_chart_bound`

## [Conclusions](Levi/Conclusions.lean) — Conditional theorems for actual complex flow boxes

Direct project dependencies: [Applications](Levi/Applications.lean), [Integration](Levi/Integration.lean), [FlowBox](Levi/FlowBox.lean), [Gauss](Levi/Gauss.lean), [Flat](Levi/Flat.lean)

`boundary_square` · `no_levi_flat_by_collar` · `no_contracting_set` · `OnWitness.supplies` · `no_levi_flat_by_witness` · `no_exceptional_minimal_set` · `leaf_closure` · `vertical_coset` · `lifted_line` · `trace_from_atlas`

## [ConeChain](Levi/ConeChain.lean) — Conformal change of the scalar Laplacian

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean)

`complex_trace` (private) · `second_comp` (private) · `lap_comp` · `lap_pull`

## [ConeCharts](Levi/ConeCharts.lean) — Smooth and holomorphic lifts to the punctured cone

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean)

`smooth_lift` · `analytic_t` · `descend_smooth` · `descend_cont` · `line_smooth`

## [ConeCofactor](Levi/ConeCofactor.lean) — Local cofactor formulas in two complex coordinates

Direct project dependencies: [ConeCharts](Levi/ConeCharts.lean), [ProjectivePlaque](Levi/ProjectivePlaque.lean)

## [ConeCurvature](Levi/ConeCurvature.lean) — The background of O(d+2) in a foliation chart

Direct project dependencies: [ConeLengths](Levi/ConeLengths.lean), [ConePotential](Levi/ConePotential.lean), [ConeSmooth](Levi/ConeSmooth.lean), [ConeScaling](Levi/ConeScaling.lean)

`mass_nonneg` · `mass_smooth` · `mass_cont` · `trans_smooth` · `logFrame_germ` · `logFrame_smooth` · `trace_cone` · `trace_frame`

## [ConeDensity](Levi/ConeDensity.lean) — Uniform approximation by projective polynomial functions

Direct project dependencies: [ConePoly](Levi/ConePoly.lean)

`hom_coord_re` · `hom_coord_im` · `hom_weight` · `const_grade` · `raiseGrade` · `add_grade` · `add_degrees` · `weighted_entry` (private) · `polynomial_entry_re` · `polynomial_entry_im` · `polynomial_separates` · `polynomial_dense`

## [ConeExtract](Levi/ConeExtract.lean) — Descending a locally uniform subsequential limit

Direct project dependencies: [ConeResidual](Levi/ConeResidual.lean), [FlatCompact](Levi/FlatCompact.lean)

`ApproxFamily.extract`

## [ConeFrames](Levi/ConeFrames.lean) — A holomorphic frame for the transverse derivative on the cone

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean), [NoEquation](Levi/NoEquation.lean)

`line_deriv_analytic` · `frame_point` · `frame_germ`

## [ConeGradLimit](Levi/ConeGradLimit.lean) — Passing to the limit in the projective gradient norm

Direct project dependencies: [PenaltySequence](Levi/PenaltySequence.lean), [EuclideanGraph](Levi/EuclideanGraph.lean)

`grad_tendsto`

## [ConeGradScaling](Levi/ConeGradScaling.lean) — Independence of the gradient from the homogeneous representative

Direct project dependencies: [ConeScaling](Levi/ConeScaling.lean)

`linear_sq` (private) · `gradSqAt_smul` · `gradSqAt_eq`

## [ConeGreen](Levi/ConeGreen.lean) — The global quadratic Green identity on the projective plane

Direct project dependencies: [ConeMean](Levi/ConeMean.lean), [ConeProduct](Levi/ConeProduct.lean), [ConeScaling](Levi/ConeScaling.lean), [ConeSmooth](Levi/ConeSmooth.lean), [FSMean](Levi/FSMean.lean)

`lap_global_smooth` · `lap_zero_mean` · `global_integrable` (private) · `cross_formula` · `cross_integrable` · `polarized_green` · `grad_sq_cross` · `grad_sq_integrable` · `global_green`

## [ConeHomogeneous](Levi/ConeHomogeneous.lean) — Laplacian of homogeneous polynomial weights on the cone

Direct project dependencies: [ConeCharts](Levi/ConeCharts.lean), [ConeScaling](Levi/ConeScaling.lean), [ConeSmooth](Levi/ConeSmooth.lean)

`planar_product` (private) · `axis_value` (private) · `axis_diff` (private) · `axis_lap` (private) · `mixed_axis_value` (private) · `trace_weight_mul` (private) · `weighted_radial` (private) · `trace_step` (private) · `radial_trace`

## [ConeJetPullback](Levi/ConeJetPullback.lean) — Pulling back the two-jet of a scalar by an affine-coordinate curve

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean), [DiskCurvature](Levi/DiskCurvature.lean)

`continuous_evaluation` (private) · `continuous_pullFirst` · `continuous_pullSecond` · `pullFirst_eq` · `pullSecond_eq` · `continuous_pullLap` · `continuous_pullDirSq` · `pullLap_eq` · `pullDirSq_eq`

## [ConeJets](Levi/ConeJets.lean) — Two-jet continuity for the projective metric

Direct project dependencies: [ConeJetPullback](Levi/ConeJetPullback.lean), [ConeCharts](Levi/ConeCharts.lean)

`chart_line_smooth` · `line_chart_germ` · `lapAt_chart` · `gradSqAt_chart` · `lap_jet` · `grad_jet`

## [ConeLengths](Levi/ConeLengths.lean) — Lengths of the projective covector and the transverse derivative

Direct project dependencies: [ConeCharts](Levi/ConeCharts.lean), [ConeFrames](Levi/ConeFrames.lean)

`transSq_of_frame` · `lift_regular` (private) · `trans_pos` · `mass_pos` · `length_eq` · `trans_change` · `frame_change`

## [ConeLevel](Levi/ConeLevel.lean) — Vanishing of the gradient on a level set

Direct project dependencies: [ConeJets](Levi/ConeJets.lean), [ChartMeasure](Levi/ChartMeasure.lean)

`ae_norm_diff` (private) · `fderiv_zero_ae` · `grad_zero_of_affine` (private) · `grad_zero_ae`

## [ConeMaximum](Levi/ConeMaximum.lean) — The projective Laplacian at a local maximum

Direct project dependencies: [ConeJets](Levi/ConeJets.lean)

`second_nonpos` · `direction_nonpos` · `planarLap_nonpos` · `lapAt_max` · `lap_max`

## [ConeMean](Levi/ConeMean.lean) — Global mean of the projective Laplacian

Direct project dependencies: [ConeMaximum](Levi/ConeMaximum.lean)

`lap_mean`

## [ConeMetric](Levi/ConeMetric.lean) — The projective metric via functions of degree zero on the cone

Direct project dependencies: [ProjectiveTools](Levi/ProjectiveTools.lean), [TransverseTheorem](Levi/TransverseTheorem.lean), [GradientSymbol](Levi/GradientSymbol.lean), [ShiftedDomain](Levi/ShiftedDomain.lean)

`axis_zero` · `axis_deriv` · `axis_analytic` · `line_zero`

## [ConeMixed](Levi/ConeMixed.lean) — The mixed first-order term on the projective plane

Direct project dependencies: [ConeProduct](Levi/ConeProduct.lean), [ConeCharts](Levi/ConeCharts.lean), [ConeScaling](Levi/ConeScaling.lean)

`linear_pair` (private) · `line_fderiv_smul` (private) · `mixedAt_smul` · `mixedAt_eq` · `mixed_cont`

## [ConePoly](Levi/ConePoly.lean) — Real homogeneous polynomials on the punctured cone

Direct project dependencies: [FSBackground](Levi/FSBackground.lean)

`linear` · `mul` · `smooth` · `degree_zero` · `smooth` · `mul`

## [ConePolyPoisson](Levi/ConePolyPoisson.lean) — Exact inversion modulo constants on polynomial functions

Direct project dependencies: [ConeHomogeneous](Levi/ConeHomogeneous.lean), [ConePolyTrace](Levi/ConePolyTrace.lean)

`PolynomialAt.lower` · `lap_scaled` · `PolynomialAt.poisson`

## [ConePolyTrace](Levi/ConePolyTrace.lean) — A Euclidean trace lowers the homogeneous degree by two

Direct project dependencies: [ConePoly](Levi/ConePoly.lean)

`diff` · `directional` · `axis_dir` · `trace`

## [ConePotential](Levi/ConePotential.lean) — The logarithmic potential for the homogeneous weight

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean)

`lap_const_mul` · `log_second` (private) · `lap_translate` (private) · `axis_weight` (private) · `axis_weight_lap` · `weight_lap`

## [ConeProduct](Levi/ConeProduct.lean) — Product and square rules in the cone metric

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean)

`smooth_line` (private) · `plan_add` (private) · `plan_mul` (private) · `lapAt_add` · `gradSqAt_nonneg` · `lapAt_mul` · `lapAt_sq` · `crossAt_comp` · `lapAt_product` · `smooth_slope` (private) · `mixedAt_smooth` · `mixedAt_continuousAt`

## [ConeRealChain](Levi/ConeRealChain.lean) — Scalar chain rule and continuity of the projective gradient norm

Direct project dependencies: [ConeCharts](Levi/ConeCharts.lean), [ConeProduct](Levi/ConeProduct.lean), [ConeSmooth](Levi/ConeSmooth.lean), [ConeScaling](Levi/ConeScaling.lean)

`planar_real_comp` (private) · `lap_real_comp` · `grad_eq_of_differentiable` · `grad_cont`

## [ConeRegularity](Levi/ConeRegularity.lean) — From the local cone graph to the classical projective equation

Direct project dependencies: [ConeResidual](Levi/ConeResidual.lean), [GraphBootstrap](Levi/GraphBootstrap.lean), [GraphEquality](Levi/GraphEquality.lean)

`regular_of_graph`

## [ConeResidual](Levi/ConeResidual.lean) — The approximate equation on the punctured cone

Direct project dependencies: [PenaltySequence](Levi/PenaltySequence.lean), [EuclideanGraph](Levi/EuclideanGraph.lean)

`cone_isOpen` · `cone_lap` · `source_cont` · `ApproxFamily.residual` · `ApproxFamily.lap_bound`

## [ConeScaling](Levi/ConeScaling.lean) — Independence of the homogeneous representative

Direct project dependencies: [ConeChain](Levi/ConeChain.lean)

`line_smul_germ` · `weight_sum_smul` · `lapAt_smul` · `transSq_smul` · `massAt_smul` · `lapAt_eq` · `transSq_eq` · `massAt_eq`

## [ConeSmooth](Levi/ConeSmooth.lean) — Smooth cone expressions

Direct project dependencies: [ConeMetric](Levi/ConeMetric.lean), [NoEquation](Levi/NoEquation.lean)

`weight_smooth` · `massAt_smooth` · `axis_joint` (private) · `line_joint` (private) · `dir_joint` (private) · `lapAt_smooth` · `gradSqAt_smooth` · `transSq_smooth`

## [ConeSourceLimit](Levi/ConeSourceLimit.lean) — Convergence of the right hand side and the lifted Laplacians

Direct project dependencies: [ConeResidual](Levi/ConeResidual.lean)

`joint` (private) · `ApproxFamily.lap_limit` · `graph_of_limit`

## [Consequences](Levi/Consequences.lean) — Leafwise consequences of the two density arguments

Direct project dependencies: [Targets](Levi/Targets.lean)

`cone_closure` · `Presents.leaf_real_dichotomy` · `SmoothLeviFlat.algebraic_part_eq` · `SmoothLeviFlat.nonalgebraic_open`

## [ContactReduction](Levi/ContactReduction.lean) — Reduction of §7 to contact estimates for the chosen views

Direct project dependencies: [AdaptedFrame](Levi/AdaptedFrame.lean), [Manuscript](Levi/Manuscript.lean)

`chosenConormal_carries` · `chosenConormal_at` · `preparation_of_contact` · `theoremB_of_contact`

## [CountableCover](Levi/CountableCover.lean) — A countable family of real algebraic equations

Direct project dependencies: [BaireDisc](Levi/BaireDisc.lean), [DiscDensity](Levi/DiscDensity.lean), [TypicalPlaque](Levi/TypicalPlaque.lean)

`CountableRealCover.mono` · `no_cover_at_germ` · `SmoothLeviFlat.nonalgebraic_dense` · `SmoothLeviFlat.no_countable_cover_at` · `SmoothLeviFlat.no_countable_cover` · `Presents.no_countable_cover_at` · `Presents.no_countable_cover` · `Presents.closure_of_countable_cover`

## [CountableDiagonal](Levi/CountableDiagonal.lean) — Simultaneous local uniform limits in countably many spaces

Direct project dependencies: [DiagonalLimit](Levi/DiagonalLimit.lean)

`simultaneous_extraction`

## [CountableSection](Levi/CountableSection.lean) — Countability tests for singularities in leaf closures

Direct project dependencies: [PerfectSection](Levi/PerfectSection.lean)

`perfect_uncountable` · `Presents.uncountable_section` · `Presents.closure_of_countable_section` · `Presents.uncountable_transverse`

## [CoveringDisks](Levi/CoveringDisks.lean) — Analytic disk lifting from a holomorphic covering

Direct project dependencies: [OverlapGradient](Levi/OverlapGradient.lean)

`DiskAt.hol_of_continuous_lift` · `DiskAt.lifts_of_covering` · `DiskAt.uniformized_of_covering`

## [Curvature](Levi/Curvature.lean) — Necessary conditions in Parts I and II

`lyapunov` · `poly_mono` · `test_positive` · `gradient` · `variance` · `cubic` · `weighted` · `strict_max` · `curvature_bound` · `radial_comparison` · `quotient_decreasing` · `sharp_formula` · `sharp_constant` · `model_bound` · `schwarzian_variance` · `schwarzian_strict`

## [CutRealization](Levi/CutRealization.lean) — Passing from ambient Lipschitz cutoffs to §6

Direct project dependencies: [ProjectiveCutoffs](Levi/ProjectiveCutoffs.lean), [ManuscriptGluing](Levi/ManuscriptGluing.lean)

`derivative` · `toMetricData_data`

## [DampedEquation](Levi/DampedEquation.lean) — Damped semilinear equations on the whole projective plane

Direct project dependencies: [ClampedApprox](Levi/ClampedApprox.lean)

`damped_approx`

## [Darboux](Levi/Darboux.lean) — Propagation of Darboux equations and their singular loci

Direct project dependencies: [Gradient](Levi/Gradient.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`extend_analytic` · `Generated.hol` · `Generated.weaken` · `Generated.partial` · `grad_swap` · `Stable.extend` · `zero_of_deriv_bigO` · `mul_bound` (private) · `Generated.bound` · `resolve` · `Stable.along` · `Presents.lift_tangent` · `Presents.system_saturated` · `Darboux.single` · `Presents.darboux_zero` · `Presents.darboux_saturated`

## [DeletedInterior](Levi/DeletedInterior.lean) — Interior estimates up to the transverse deleted set

Direct project dependencies: [ClassicalPlaque](Levi/ClassicalPlaque.lean), [PlaqueInterior](Levi/PlaqueInterior.lean), [PlaneCutoffs](Levi/PlaneCutoffs.lean)

`FirstEnergy.mono` · `open_domain` · `transverse_cont` (private) · `outer_test` (private) · `deleted_interior`

## [DenseDenominator](Levi/DenseDenominator.lean) — Density of projective points with nonvanishing denominator

Direct project dependencies: [TaylorPolynomial](Levi/TaylorPolynomial.lean), [ProjectiveFoliation](Levi/ProjectiveFoliation.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`eval_scale` · `dense_denominator`

## [DensityContinuous](Levi/DensityContinuous.lean) — Continuity of the extremal disk density on a bounded open set

Direct project dependencies: [InfiniteArea](Levi/InfiniteArea.lean)

`harnack_upper` (private) · `omitted_separation` (private) · `eventually_translate_subdisk` · `radius_upperSemicontinuousAt` · `radius_continuousAt` · `diskDensity_continuousOn`

## [Dependence](Levi/Dependence.lean) — Tangent vectors to the cone over a saturated set

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean)

`frozen_error` (private) · `compare_lifts` (private) · `Presents.cone_curve` · `Presents.cone_kernel` · `Presents.cone_dependenceAt` · `Presents.cone_dependence`

## [DiagonalLimit](Levi/DiagonalLimit.lean) — Local convergence along an exhaustion

Direct project dependencies: [LimitEnergy](Levi/LimitEnergy.lean)

`TailEquicontinuous.subseq` · `TailEquicontinuous.cauchy` · `TailEquicontinuous.locally_uniform` · `TailEquicontinuous.extract`

## [DirectionAgreement](Levi/DirectionAgreement.lean) — From projective conormal directions to affine defining forms

Direct project dependencies: [LineGerm](Levi/LineGerm.lean), [ReducedExtension](Levi/ReducedExtension.lean)

`Carries.congr` · `MatchesOn.of_dense` · `affine_nonzero` (private) · `direction_wedge` (private) · `MatchesOn.localAgreement` · `Presents.extends_of_match`

## [Dirichlet](Levi/Dirichlet.lean) — Part V, p. 7. An ordered linear solver gives a nonlinear weak solution

Direct project dependencies: [Transverse](Levi/Transverse.lean)

`rhs_mono` · `increasing_rhs` · `ordered_step` · `iterate_bounds` · `iterate_mono` · `iterate_tendsto` · `limit_bounds` · `limit_measurable` · `weak_limit` · `weak_exists` · `forcing_exists` · `lower_shift` · `upper_shift`

## [DiscDensity](Levi/DiscDensity.lean) — Real Zariski density of a holomorphically dense disc germ

Direct project dependencies: [Targets](Levi/Targets.lean)

`Polarizable.germ_pair` · `real_dense_germ`

## [DiscFactor](Levi/DiscFactor.lean) — An irreducible equation along a holomorphic disc germ

Direct project dependencies: [Least](Levi/Least.lean)

`disc_product` (private) · `disc_factor`

## [DiskAutomorphism](Levi/DiskAutomorphism.lean) — Möbius automorphisms and lifting at every center of the disk

Direct project dependencies: [OverlapGradient](Levi/OverlapGradient.lean)

`shift_difference` · `shift_gap` (private) · `shift_lt` · `shift_ne` · `shift_disk` · `shift_symm` · `shift_left` · `shift_lifts` · `disk_automorphism` · `shift_deriv_norm` · `shift_deriv` · `shift_deriv_eq` · `shift_deriv_neg`

## [DiskBlaschke](Levi/DiskBlaschke.lean) — A disk self-map with a prescribed omitted branch value

Direct project dependencies: [DiskAutomorphism](Levi/DiskAutomorphism.lean)

`exp_half_sq` (private) · `sq_in_disk` (private) · `disk_square_root` · `branch_strict` (private) · `branch_lifts` (private) · `branch_deriv` (private) · `branched_disk`

## [DiskCovering](Levi/DiskCovering.lean) — Uniformization by a holomorphic covering of the chosen component

Direct project dependencies: [SheetCovering](Levi/SheetCovering.lean), [DiskSheets](Levi/DiskSheets.lean), [CoveringDisks](Levi/CoveringDisks.lean)

`DiskAt.covering_of_lifts` · `DiskAt.preconnected_of_covering` · `covering_disk_of_preconnected` · `covering_disk_of_bounded`

## [DiskCurvature](Levi/DiskCurvature.lean) — The curvature equation for the transverse disk density

Direct project dependencies: [Plane](Levi/Plane.lean), [OverlapGradient](Levi/OverlapGradient.lean)

`planarLap_congr` · `planarLap_const_add` · `planarLap_sub` · `re_deriv` (private) · `planarLap_re` · `planarLap_log_norm` · `denominator_deriv` (private) · `denominator_second` (private) · `planarLap_denominator` · `UniformizedAt.develop` · `local_curvature` (private) · `UniformizedAt.log_pullback` · `UniformizedAt.log_density` · `UniformizedAt.smooth_pullback` · `UniformizedAt.smooth_density` · `disk_overlap_equation`

## [DiskMinimizer](Levi/DiskMinimizer.lean) — Minimizing over disk maps with the projection property

Direct project dependencies: [LiftLimit](Levi/LiftLimit.lean), [DiskAutomorphism](Levi/DiskAutomorphism.lean)

`LiftsAtAllCenters.noncritical` · `LiftsAtAllCenters.comp_omitting` · `exists_lifting_minimizer`

## [DiskSheets](Levi/DiskSheets.lean) — Sheets and the image of a uniformizing disk

Direct project dependencies: [BoundedUniformization](Levi/BoundedUniformization.lean)

`LiftsAtAllCenters.sheet` · `DiskAt.image_of_lifts`

## [DistanceCut](Levi/DistanceCut.lean) — A family of cutoffs from the distance to a closed set

Direct project dependencies: [ScalarComparison](Levi/ScalarComparison.lean)

`stepSize_pos` · `stepSize_zero` · `distanceCut_range` · `distanceCut_limit` · `distanceCut_support` · `distanceCut_control` · `distanceCut_lip`

## [Elimination](Levi/Elimination.lean) — Elimination in a pair of relatively prime equations

`clear_pair` (private) · `coprime_map` · `constant_combination` · `rel_equiv` (private) · `eliminate_first` · `eliminate`

## [EllipticFields](Levi/EllipticFields.lean) — Uniform local ellipticity from pointwise positivity

Direct project dependencies: [PlaqueInterior](Levi/PlaqueInterior.lean)

`Fields.mono` · `positive_minimum` (private) · `elliptic_of_compact` · `fields_of_compact`

## [EntirePolynomial](Levi/EntirePolynomial.lean) — Entire homogeneous functions on the cone

`inv_at_infinity` (private) · `lower_order` (private) · `interpolate` (private) · `along_line` · `exists_eval` · `eval_analyticAt` · `analyticAt`

## [EntireZero](Levi/EntireZero.lean) — A singularity of every projective foliation in the plane

Direct project dependencies: [PolynomialZero](Levi/PolynomialZero.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`singular`

## [EtaEnergy](Levi/EtaEnergy.lean) — Equation (6.6) in a local splitting

Direct project dependencies: [FSDivergence](Levi/FSDivergence.lean), [FSCorrection](Levi/FSCorrection.lean), [LocalEta](Levi/LocalEta.lean)

`bilinear_cost` (private) · `local_6_6`

## [EuclideanGraph](Levi/EuclideanGraph.lean) — Local uniform graph closure of the flat Laplacian on ℂ³

Direct project dependencies: [ConePoly](Levi/ConePoly.lean), [InteriorBounds](Levi/InteriorBounds.lean)

## [ExtensionCriteria](Levi/ExtensionCriteria.lean) — Interfaces for the two extension arguments

Direct project dependencies: [SlopePatch](Levi/SlopePatch.lean), [Uniqueness](Levi/Uniqueness.lean), [ClearedSlope](Levi/ClearedSlope.lean), [MatchesPropagation](Levi/MatchesPropagation.lean)

`ConnectedLineField.near` · `ConnectedLineField.form_of_germs` · `SmoothLeviFlat.collar_of_extension`

## [ExtremalDisk](Levi/ExtremalDisk.lean) — A maximizing holomorphic disk for the transverse radius

Direct project dependencies: [DensityContinuous](Levi/DensityContinuous.lean)

`equicontinuity_disk` (private) · `disk_locally_uniform` · `disk_limit_constant_near` (private) · `disk_limit` · `disk_ultralimit` · `exists_extremal_disk`

## [FS](Levi/FS.lean) — The Fubini–Study potential and its curvature square

Direct project dependencies: [Reference](Levi/Reference.lean)

`axis_zero` · `axis_coordinate` · `axis_denominator` · `potential_deriv` · `entry_formula` · `hessian` · `hessian_one` · `curvature_square` · `square_positive` · `square_integral` · `chart_weight` · `measure_eq` · `modified_integral` · `modified_positive`

## [FSBackground](Levi/FSBackground.lean) — The Fubini–Study background, with no geometric input beyond a presentation

Direct project dependencies: [ConeCurvature](Levi/ConeCurvature.lean), [ConeMixed](Levi/ConeMixed.lean), [ConeGradScaling](Levi/ConeGradScaling.lean), [ConeMaximum](Levi/ConeMaximum.lean)

`smooth_liftP` · `lap_smooth` · `lap_germ` · `gradient` · `lap_add` · `transverse_pull` · `product`

## [FSBarriers](Levi/FSBarriers.lean) — Uniform Poisson approximation on CP² and the two barriers

Direct project dependencies: [ApproxMean](Levi/ApproxMean.lean), [ConeDensity](Levi/ConeDensity.lean), [ConePolyPoisson](Levi/ConePolyPoisson.lean)

`approximate_continuous` · `approximate` · `barriers`

## [FSCorrection](Levi/FSCorrection.lean) — Proposition 4.2 on the projective plane

Direct project dependencies: [ConeRegularity](Levi/ConeRegularity.lean), [FlatGradient](Levi/FlatGradient.lean), [ConeExtract](Levi/ConeExtract.lean), [ConeGradLimit](Levi/ConeGradLimit.lean), [ConeSourceLimit](Levi/ConeSourceLimit.lean), [PenaltyFatou](Levi/PenaltyFatou.lean), [ManuscriptProgress](Levi/ManuscriptProgress.lean)

`correction` · `initial_smooth` · `proposition_4_2`

## [FSDivergence](Levi/FSDivergence.lean) — Fubini–Study divergence formula in arbitrary holomorphic flow boxes

Direct project dependencies: [FSBackground](Levi/FSBackground.lean), [CofactorDrift](Levi/CofactorDrift.lean), [CofactorInverse](Levi/CofactorInverse.lean), [CofactorFlux](Levi/CofactorFlux.lean), [CofactorLap](Levi/CofactorLap.lean), [CofactorSmooth](Levi/CofactorSmooth.lean), [LocalBoxEnergy](Levi/LocalBoxEnergy.lean)

`lift_exists` · `analytic_box` · `divergence`

## [FSMass](Levi/FSMass.lean) — Normalization of the affine Fubini–Study mass

Direct project dependencies: [Reference](Levi/Reference.lean)

`radial_derivative` (private) · `radial_limit` (private) · `radial_mass` · `ball_mass` (private) · `mass_eq` · `fs_volume` · `curvature_mass`

## [FSMean](Levi/FSMean.lean) — Vanishing mean of the Fubini–Study Laplacian

Direct project dependencies: [FSMeanPartition](Levi/FSMeanPartition.lean), [AffineMean](Levi/AffineMean.lean)

`fs_mean`

## [FSMeanPartition](Levi/FSMeanPartition.lean) — Localizing the Fubini–Study mean identity

Direct project dependencies: [FSBackground](Levi/FSBackground.lean), [Source](Levi/Source.lean)

`lap_finset_sum` · `fs_mean_of_affine`

## [FSPositive](Levi/FSPositive.lean) — Full support of the projective volume

Direct project dependencies: [Reference](Levi/Reference.lean)

`mk_mem_range_affine` · `affine_denseRange`

## [FiniteTransport](Levi/FiniteTransport.lean) — Finite Taylor contact under a genuine change of smooth graphs

Direct project dependencies: [JetRadius](Levi/JetRadius.lean)

`Transport.finite_remainder` · `FiniteGraph.remainder` · `ChartContact.finite_contact`

## [Flat](Levi/Flat.lean) — Strictly positive leafwise trace by separation

`improvable_open` · `improvable_convex` · `separate` · `improvement_iff` · `support_nonempty` · `support_closed` · `positive_trace` · `uniform_trace` · `saturated_of_transfer` · `uniform_trace_of_transfer` · `profile_deriv` · `profile_second` · `annular_positive` · `plaque_test` · `transport_step` · `saturated_of_plaques` · `uniform_trace_of_plaques`

## [FlatBump](Levi/FlatBump.lean) — A radial pair of compactly supported test functions on ℂ³

Direct project dependencies: [FlatCalculus](Levi/FlatCalculus.lean)

`glue_diff` (private) · `profile_smooth` (private) · `support_of_weight` (private) · `flat_bump`

## [FlatCalculus](Levi/FlatCalculus.lean) — Euclidean calculus on the projective cone

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean)

`sum_axes` · `coord_le` · `coordA_unitA` · `weight_axes` · `weight_along` · `contDiff_along` · `along_comm` · `axis_first` (private) · `axis_second` (private) · `flatLap_eq` · `contDiff_flatLap` · `flatLap_along`

## [FlatCompact](Levi/FlatCompact.lean) — Local compactness from the flat gradient estimate

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean)

`flat_tail_gradient` (private) · `flat_extract`

## [FlatEstimate](Levi/FlatEstimate.lean) — An interior bound for one Cartesian derivative

Direct project dependencies: [FlatBump](Levi/FlatBump.lean), [FlatMean](Levi/FlatMean.lean), [FlatParts](Levi/FlatParts.lean), [FlatCalculus](Levi/FlatCalculus.lean)

`scaled_mem` (private) · `moment_bound` (private) · `endpoint_bound` (private) · `axis_gradient`

## [FlatGradient](Levi/FlatGradient.lean) — Interior gradient bound on the punctured cone

Direct project dependencies: [FlatEstimate](Levi/FlatEstimate.lean), [FlatLocalize](Levi/FlatLocalize.lean)

`flat_gradient`

## [FlatLocalize](Levi/FlatLocalize.lean) — Localizing the flat gradient estimate

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean)

`flatLap_germ` · `flat_extend` · `gradient_of_global`

## [FlatMean](Levi/FlatMean.lean) — Derivative of a localized Euclidean mean

Direct project dependencies: [FlatCalculus](Levi/FlatCalculus.lean), [FlatParts](Levi/FlatParts.lean)

`integrable_slice` (private) · `mean_deriv` (private) · `moment_parts` (private) · `mean_diff` (private) · `mean_slope`

## [FlatParts](Levi/FlatParts.lean) — Integration by parts under an affine rescaling

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean), [LipschitzIntegral](Levi/LipschitzIntegral.lean)

`scaled_parts`

## [FlowBox](Levi/FlowBox.lean) — Holomorphic flow boxes and locally straightened hypersurfaces

Direct project dependencies: [Minimal](Levi/Minimal.lean), [Straighten](Levi/Straighten.lean)

`t_nhds` · `transition_regular` · `plaque_connected` · `LeviFlat.regular` · `LeviFlat.change` · `LeviFlat.contains_plaque` · `LeviFlat.saturated` · `LeviFlat.regular_compact` · `LeviFlat.minimal_subset` · `transverse_open` · `LeviFlat.interior_empty` · `LeviFlat.accumulates` · `LeviFlat.witness` · `of_contracting` · `LeviFlat.chart_equation`

## [Flux](Levi/Flux.lean) — A second cancellation and a finite-cut estimate for Part V

Direct project dependencies: [Integration](Levi/Integration.lean)

`lift_cancellation` · `density_energy` · `energy_nonneg` · `ref_zero` · `primitive` · `flux_refined` · `flux_bound` · `pair_formula` · `torsion_formula` · `mass` · `square_flux` · `pointwise` · `finite_cut` · `approximate` · `Absorption.nonpos` · `shell_pointwise` · `shell_cut` · `shells_nonpos`

## [ForcingBound](Levi/ForcingBound.lean) — The weighted forcing estimate, (3.5)–(3.6)

Direct project dependencies: [LocalGluing](Levi/LocalGluing.lean), [ProductRemainder](Levi/ProductRemainder.lean)

`gap_scaled` (private) · `weighted_sq` (private) · `forcing_bound`

## [Forms](Levi/Forms.lean) — The pointwise part of the two Chern number arguments

`primitiveError_nonneg` · `square_formula` · `primitive_square` · `energy_eq_twice_row` · `primitive_bound` · `wedge_diff` · `Covector.psi_square` · `Covector.psi_trace` · `trace_H` · `torsion_nonneg` · `subtract_square` · `exact_gap` · `upper` · `sign` · `equality_iff`

## [FrameChange](Levi/FrameChange.lean) — Logarithmic densities relative to a local frame

Direct project dependencies: [LocalGluing](Levi/LocalGluing.lean)

`boxDensity_pos` · `Transition.frame_change` · `frame_length`

## [FrameField](Levi/FrameField.lean) — Geometry needed before using the analytic estimates of §6

Direct project dependencies: [CutRealization](Levi/CutRealization.lean), [ProjectiveWeight](Levi/ProjectiveWeight.lean), [GradientSymbol](Levi/GradientSymbol.lean)

`Initial.root_sq` · `matches_metric` · `Background.plaque_energies`

## [Gauss](Levi/Gauss.lean) — The two-torus argument in Part VI, page 11

Direct project dependencies: [Applications](Levi/Applications.lean)

`complete_square` · `positive_of_square` · `nonprojective` · `BaseLocus.free` · `descends` · `vertical_fiber` · `torus_fiber` · `nonprojective_fiber`

## [GermDarboux](Levi/GermDarboux.lean) — From a single tangent germ to a global invariant curve

Direct project dependencies: [AlgebraicObstruction](Levi/AlgebraicObstruction.lean), [DiscFactor](Levi/DiscFactor.lean), [Reduced](Levi/Reduced.lean)

`minor_zero` (private) · `locally_const_ratio` (private) · `frequent_nonradial` · `divides_germ` (private) · `Form.darboux_of_germ` · `Presents.curve_of_germ` · `Presents.plaque_germ` · `Presents.curve_of_plaque` · `Presents.typical_leaf_at` · `Presents.closures_of_germ` · `Presents.invariant_iff_leaf`

## [GermGlue](Levi/GermGlue.lean) — Gluing germs over a compact set

`glue_near_compact`

## [GlobalEnergyTransfer](Levi/GlobalEnergyTransfer.lean) — From integrability in flow boxes to global integrability in projective volume

Direct project dependencies: [BoxEnergyTransfer](Levi/BoxEnergyTransfer.lean), [DeletedInterior](Levi/DeletedInterior.lean)

`Presents.push_integrable` · `Presents.global_integrable` · `Presents.global_integrable_iff`

## [GlobalIntegrability](Levi/GlobalIntegrability.lean) — Integrability of the forcing term on the open complement

Direct project dependencies: [ProjectiveBarriers](Levi/ProjectiveBarriers.lean)

`integrable_forcing_of_local` · `combine_integrals`

## [GlobalWeight](Levi/GlobalWeight.lean) — A global weight on the complement, independent of uniformization

Direct project dependencies: [RatioWeights](Levi/RatioWeights.lean), [ProxyWeight](Levi/ProxyWeight.lean)

`envelope_ratio` · `envelope_mass` · `Presents.weight_of_leaf`

## [GluedEnergy](Levi/GluedEnergy.lean) — Local estimates for the averaged logarithmic correction in Lemma 3.3

Direct project dependencies: [PlaneEnergy](Levi/PlaneEnergy.lean)

`overlapSum_zero` · `overlap_bound` · `transverse_integrable` · `cont` (private) · `add` (private) · `single_bound` (private) · `glued_energy`

## [Gluing](Levi/Gluing.lean) — Construction of the initial scalar data, §§3–4

Direct project dependencies: [LogModel](Levi/LogModel.lean), [BoxSmooth](Levi/BoxSmooth.lean)

`Presents.smoothPull` · `expansion` · `exists_initial`

## [Gradient](Levi/Gradient.lean) — Homogeneous differentiation on the projective cone

Direct project dependencies: [ProjectiveClosure](Levi/ProjectiveClosure.lean), [Ratio](Levi/Ratio.lean)

`grad_apply` · `grad_analytic` · `grad_diff` · `grad_hom` · `grad_euler` · `cone_nonempty`

## [GradientSymbol](Levi/GradientSymbol.lean) — Metric control of the local gradient from the symbol of the Laplacian

Direct project dependencies: [PlaqueFirst](Levi/PlaqueFirst.lean), [EllipticFields](Levi/EllipticFields.lean)

`divFlux_sq` · `gradient_bound_of_symbol` · `controlsGradient_of_symbol` · `Presents.controlsGradient_of_divFlux`

## [GraphBootstrap](Levi/GraphBootstrap.lean) — Interior regularity in the local graph of the flat Laplacian

Direct project dependencies: [GraphGradient](Levi/GraphGradient.lean), [GraphDirection](Levi/GraphDirection.lean)

`GraphOn.gain` · `GraphOn.bootstrap`

## [GraphDirection](Levi/GraphDirection.lean) — Differentiating a uniform limit in the graph of the flat Laplacian

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean), [ConePotential](Levi/ConePotential.lean)

`diffQ_smooth` (private) · `diffQ_lap` (private) · `diffQ_error` (private) · `diffQ_control` (private) · `graph_diffQ` (private) · `GraphOn.along`

## [GraphEquality](Levi/GraphEquality.lean) — The smooth locus of the closed graph of the flat Laplacian

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean)

`axis_pull_smooth` (private) · `flatLap_smooth` · `flat_sub` (private) · `flat_scale` (private) · `flat_max` (private) · `norm_le_weight` (private) · `defect_nonpos` (private) · `GraphOn.eq`

## [GraphExtension](Levi/GraphExtension.lean) — Local graph part of Proposition 7.1

Direct project dependencies: [JetSlices](Levi/JetSlices.lean), [SlopeBounds](Levi/SlopeBounds.lean), [Bidisk](Levi/Bidisk.lean), [MovingJet](Levi/MovingJet.lean), [CompatibleRadius](Levi/CompatibleRadius.lean)

`slope_smooth` · `height_small` · `identify` · `extension_of_bounds` · `extension`

## [GraphGradient](Levi/GraphGradient.lean) — First derivatives in the local graph closure of the flat Laplacian

Direct project dependencies: [EuclideanGraph](Levi/EuclideanGraph.lean)

`flatLap_sub` (private) · `gradient_cauchy_ball` (private) · `graph_gradient` · `GraphOn.c1`

## [GraphParameter](Levi/GraphParameter.lean) — Inverting the plaque parameter with a real transverse variable

Direct project dependencies: [LineGerm](Levi/LineGerm.lean)

`horizontal_apply` (private) · `horizontal_ne` · `invertible` (private) · `make_inverse`

## [GreenDirichlet](Levi/GreenDirichlet.lean) — Green's formula for a bounded interior domain

Direct project dependencies: [GreenProduct](Levi/GreenProduct.lean), [GreenProfile](Levi/GreenProfile.lean), [GreenLimit](Levi/GreenLimit.lean), [GreenTruncation](Levi/GreenTruncation.lean)

`green_fs`

## [GreenLimit](Levi/GreenLimit.lean) — Removing the truncation in Green's identity

Direct project dependencies: [Transverse](Levi/Transverse.lean)

`green_limit`

## [GreenProduct](Levi/GreenProduct.lean) — Continuous products and measurable energy on a Dirichlet domain

Direct project dependencies: [ConeGreen](Levi/ConeGreen.lean), [ConeLevel](Levi/ConeLevel.lean), [ConeRealChain](Levi/ConeRealChain.lean)

`dirichlet_product` · `dirichlet_product_integrable` · `dirichlet_energy_measurable` · `dirichlet_energy_zero` · `truncation_integral`

## [GreenProfile](Levi/GreenProfile.lean) — Smooth test profiles for Green's formula

Direct project dependencies: [Truncate](Levi/Truncate.lean)

`prim_deriv` (private) · `prim_smooth` (private) · `prim_zero` (private) · `cutoff_smooth` (private) · `cutoff_zero` (private) · `cutoff_bound` (private) · `cutoff_limit` (private) · `prim_limit` (private) · `green_profiles`

## [GreenTransfer](Levi/GreenTransfer.lean) — Green's identity on the open complement

Direct project dependencies: [LinearExhaustion](Levi/LinearExhaustion.lean)

`transfer_green`

## [GreenTruncation](Levi/GreenTruncation.lean) — Applying a smooth Green test across a Dirichlet boundary

Direct project dependencies: [ConeGreen](Levi/ConeGreen.lean), [ConeRealChain](Levi/ConeRealChain.lean), [FSBackground](Levi/FSBackground.lean), [LinearExhaustion](Levi/LinearExhaustion.lean)

`green_truncation`

## [HolomorphicCollar](Levi/HolomorphicCollar.lean) — Proposition 7.1 from the smooth foliated charts of the hypersurface

Direct project dependencies: [NineSystem](Levi/NineSystem.lean), [NineCover](Levi/NineCover.lean), [ExtensionCriteria](Levi/ExtensionCriteria.lean)

`local_line` · `extend` · `SmoothLeviFlat.collar` · `proposition_7_1`

## [HomogeneousRatio](Levi/HomogeneousRatio.lean) — Radially constant quotients of analytic germs

Direct project dependencies: [TaylorPolynomial](Levi/TaylorPolynomial.lean)

`radial_series` (private) · `radial_taylor_eq` · `exists_radial_taylor_ne` · `exists_homogeneous_ratio`

## [Hyperplane](Levi/Hyperplane.lean) — Compact sets carrying holomorphic discs in the projective plane

Direct project dependencies: [Projective](Levi/Projective.lean)

`support_identity` (private) · `weight_nn` (private) · `wt_zero` (private) · `constant_of_weight_max` · `gauge_eq` (private) · `mk_gauge` (private) · `HasDiscs.meets` · `HasDiscs.meets_line`

## [InfiniteArea](Levi/InfiniteArea.lean) — A disk-density proof of Lemma 4.1

Direct project dependencies: [Annuli](Levi/Annuli.lean), [Lattice](Levi/Lattice.lean), [Localization](Levi/Localization.lean)

`lift_cosh` (private) · `cosh_bound` (private) · `period_ne` (private) · `schottky_pos` (private) · `schottky_bound` · `model_continuous` (private) · `two_puncture_lower` · `diskDensity_infinite_area` · `transverse_area` · `radius_eq_zero_off` (private) · `derivatives_bounded` (private) · `radius_lowerSemicontinuous` · `diskDensity_measurable` · `infinite_area_product`

## [Integration](Levi/Integration.lean) — Integrating the local formulas

Direct project dependencies: [Transgression](Levi/Transgression.lean), [Chern](Levi/Chern.lean)

`read` · `first_identity` · `second_identity` · `identity` · `smooth_stokes` · `smooth_nonpos` · `cutoff_stokes` · `integrable_weighted_ref` · `integrable_flux` · `stokes` · `nonpos` · `rigidity`

## [InteriorBounds](Levi/InteriorBounds.lean) — Compactness from interior estimates of all fixed orders

Direct project dependencies: [CountableDiagonal](Levi/CountableDiagonal.lean)

`finite_covariant` · `smooth_derivative` · `InteriorBounds.equicontinuous` · `InteriorBounds.pointwise` · `InteriorBounds.subseq` · `InteriorBounds.extract`

## [InteriorExhaustion](Levi/InteriorExhaustion.lean) — From fixed-domain classical solutions to a corrected metric

Direct project dependencies: [ProjectiveLimit](Levi/ProjectiveLimit.lean)

`bounded` · `finite` · `lap_integrable` · `test_eq` · `exhaustion` · `corrected`

## [Interpolation](Levi/Interpolation.lean) — A dense two-coordinate projection of the punctured cone

Direct project dependencies: [Ratio](Levi/Ratio.lean)

`HasDiscs.infinite` · `infinite_slice` · `along_polynomial` (private) · `interpolate` (private) · `dense_projection_of_infinite` · `HasDiscs.dense_projection`

## [IntersectionGradient](Levi/IntersectionGradient.lean) — Gradient localization from only the two larger disks

Direct project dependencies: [DiskCurvature](Levi/DiskCurvature.lean)

`centered_ball` · `diskDensity_unit` · `conformal_norm` (private) · `restricted_gradient` · `disk_overlap_gradient_of_lifts`

## [Isolated](Levi/Isolated.lean) — The singular locus of a reduced form is finite

Direct project dependencies: [Bezout](Levi/Bezout.lean), [ProjectiveFoliation](Levi/ProjectiveFoliation.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`finite_triple_zeros` · `Form.eval_coeff` · `Presents.finite_singular`

## [JAngle](Levi/JAngle.lean) — Strict descent of the angular spread for the cyclic field

Direct project dependencies: [JBase](Levi/JBase.lean)

`le_hi` · `lo_le` · `exists_hi` · `exists_lo` · `spread_nonneg` · `sub_le_spread` · `spread_lt_iff` · `continuous_hi` · `continuous_lo` · `continuous_spread` · `continuous_mid` · `continuous_beta` · `cyclic_sum` (private) · `lo_le_mid` · `mid_le_hi` · `abs_beta_le` · `beta_hi` · `beta_lo` · `active_decrease` · `right_decrease` · `spread_decreases` · `spread_sub`

## [JBase](Levi/JBase.lean) — The homogeneous Jouanolou field and its angular coordinates

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean)

`polar_mul` · `polar_pow` · `polar_ne` · `continuous_polar`

## [JCauchy](Levi/JCauchy.lean) — Stability from uniform control of the form alone

Direct project dependencies: [JNear](Levi/JNear.lean)

`derivative_bound` (private) · `Close.near` · `unit_bound` (private) · `close_of_coefficients`

## [JCompact](Levi/JCompact.lean) — Compact sectors in the space of radii and lifted angles

Direct project dependencies: [JRadial](Levi/JRadial.lean), [JAngle](Levi/JAngle.lean)

`continuous_vec` · `compact_region` · `cosines_bound`

## [JConjugate](Levi/JConjugate.lean) — Projective changes of coordinates for Jouanolou foliations

Direct project dependencies: [Jouanolou](Levi/Jouanolou.lean)

`transform_eval` (private) · `linearPullback_apply` · `pullback_conjugate` · `Conjugate.trapped` · `preimage_axis` (private) · `transformed_line_point` · `Conjugate.no_exceptional` · `Conjugate.leaf_closure` · `Conjugate.no_smooth_tangent` · `pullback_leaf_closure`

## [JConvergence](Levi/JConvergence.lean) — Convergence of the local Jouanolou field and its derivative

Direct project dependencies: [JNear](Levi/JNear.lean)

`field_diff` · `field_deriv` (private) · `near_eval` (private) · `near_A` · `near_field` · `near_df`

## [JCritical](Levi/JCritical.lean) — A first-order obstruction to a constrained minimum

Direct project dependencies: [JNear](Levi/JNear.lean), [JConvergence](Levi/JConvergence.lean)

`square_deriv` (private) · `pair_deriv` (private) · `affine_arc` (private) · `critical_pair` · `pair_left_scale` (private) · `critical_unit`

## [JDirections](Levi/JDirections.lean) — Kernels converge at regular points

Direct project dependencies: [JUpperArc](Levi/JUpperArc.lean), [JNear](Levi/JNear.lean), [JLimit](Levi/JLimit.lean)

`correct_kernel` (private) · `nearby_arcs` · `limit_direction`

## [JExclusion](Levi/JExclusion.lean) — A compactness proof of the Jouanolou sector exclusion

Direct project dependencies: [JCompact](Levi/JCompact.lean), [JPolar](Levi/JPolar.lean), [JLyapunov](Levi/JLyapunov.lean), [JMinimum](Levi/JMinimum.lean)

`normR_sum` · `Trapped.normalize` · `Trapped.aligned` · `Trapped.descent` · `Trapped.sector_impossible`

## [JForm](Levi/JForm.lean) — From a Jouanolou presentation to a closed homogeneous set

Direct project dependencies: [JBase](Levi/JBase.lean), [Realize](Levi/Realize.lean), [PerfectSection](Levi/PerfectSection.lean)

`annihilates` · `zero_of_radial` · `cone_closed` · `trapped` · `axis` (private) · `other_axis` (private) · `line_point`

## [JIntrinsic](Levi/JIntrinsic.lean) — Exclusion for the homogeneous field without a foliation atlas

Direct project dependencies: [Jouanolou](Levi/Jouanolou.lean), [JZero](Levi/JZero.lean), [JVertex](Levi/JVertex.lean)

`Trapped.only_zero` · `has_singularity`

## [JLimit](Levi/JLimit.lean) — Upper limits of invariant cones

Direct project dependencies: [JNear](Levi/JNear.lean)

`upper_closed` · `upper_scale` · `upper_nontrivial`

## [JLinear](Levi/JLinear.lean) — Linear contraction at every affine Jouanolou singularity

Direct project dependencies: [JNear](Levi/JNear.lean)

`decompose` (private) · `coords` (private) · `singular_norm` · `isolated_affine_zero` · `phases` (private) · `sink_re` (private) · `sink_formula` (private) · `linear_sink`

## [JLyapunov](Levi/JLyapunov.lean) — A Lyapunov function on the radial ratios of the Jouanolou field

Direct project dependencies: [JBase](Levi/JBase.lean)

`V_continuousAt` · `slope_continuousAt` · `ratio_vel` (private) · `x_part` (private) · `y_part` (private) · `V_hasDerivAt` · `power_pair` (private) · `dissipation` (private) · `slope_zero_phase` · `slope_neg`

## [JMinimizer](Levi/JMinimizer.lean) — Local minimizers near a limiting affine singularity

Direct project dependencies: [JLinear](Levi/JLinear.lean), [JConvergence](Levi/JConvergence.lean)

`min_selection` (private) · `pair_limit` (private) · `affine_minima`

## [JMinimum](Levi/JMinimum.lean) — Compact descent along local arcs

Direct project dependencies: [JAngle](Levi/JAngle.lean)

`compact_slice` (private) · `compact_descent`

## [JNear](Levi/JNear.lean) — Local stability of exclusion near the cyclic homogeneous form

Direct project dependencies: [JForm](Levi/JForm.lean), [JIntrinsic](Levi/JIntrinsic.lean), [JSingular](Levi/JSingular.lean)

`pair_continuous` · `pair_nonneg` · `pair_zero` · `field_zero`

## [JNeighborhood](Levi/JNeighborhood.lean) — A neighbourhood of the Jouanolou form

Direct project dependencies: [JStability](Levi/JStability.lean), [JCauchy](Levi/JCauchy.lean), [JConjugate](Levi/JConjugate.lean)

`Excludes.hit` · `Excludes.smooth_hit` · `Excludes.no_regular_compact` · `Excludes.no_exceptional` · `Excludes.leaf_closure` · `Excludes.pullback` · `stable_close` · `stable_leaf_closure` · `stable_smooth_hit`

## [JOrbit](Levi/JOrbit.lean) — Leafwise reachability using only polynomial trajectories

Direct project dependencies: [JShort](Levi/JShort.lean), [SmoothRealize](Levi/SmoothRealize.lean), [JIntrinsic](Levi/JIntrinsic.lean), [Consequences](Levi/Consequences.lean)

`orbit_invariant` · `InvariantBySegments.orbit_subset` · `approx_arc` (private) · `direction_of_short` · `InvariantBySegments.direction` · `closure_hit_of_estimate` · `invariant_closure` · `orbit_closure` · `smooth_hit`

## [JPolar](Levi/JPolar.lean) — Local real polar coordinates along a complex trajectory

Direct project dependencies: [JBase](Levi/JBase.lean)

`rotate_ratio` (private) · `exp_rotate` (private) · `hasDeriv_polar` · `Trapped.polar_arc`

## [JRadial](Levi/JRadial.lean) — A compact radial region with inward velocities

Direct project dependencies: [JBase](Levi/JBase.lean)

`exists_barrier` · `closed_bounds` · `Barrier.pos` · `Barrier.le_one` · `Barrier.inward` · `lower_eventually` (private) · `Barrier.eventually_bounds` · `hasDeriv_normalized`

## [JResults](Levi/JResults.lean) — Coefficient neighbourhood and explicit accumulation points

Direct project dependencies: [JNeighborhood](Levi/JNeighborhood.lean), [JOrbit](Levi/JOrbit.lean), [JSingular](Levi/JSingular.lean)

`stable_coefficients` · `stable_family` · `root_of_zero` · `orbit_root`

## [JSectorEntry](Levi/JSectorEntry.lean) — Diagonal symmetry and entry from the coordinate line

Direct project dependencies: [JBase](Levi/JBase.lean)

`diagonal_smul` · `diagonal_inv` · `diagonal_J` · `Trapped.diagonal_preimage` · `narrow_root` · `argument_at_zero` (private) · `entry_at_line` · `sector_entry`

## [JShort](Levi/JShort.lean) — Uniform short complex-time steps for smooth vector fields

Direct project dependencies: [JViability](Levi/JViability.lean)

`bounded_solution` (private) · `endpoint_estimate` (private) · `short_step_of_smooth` · `short_step`

## [JSingular](Levi/JSingular.lean) — Singularities and reduction of the Jouanolou form

Direct project dependencies: [JForm](Levi/JForm.lean), [Reduced](Levi/Reduced.lean)

`regular_infinity` · `affine_zero` · `affine_ne` (private) · `singularPoint_injective` · `singular_iff` · `singular_eq` · `finite_singular` · `reduced` · `singular_ncard` · `form_reduced`

## [JStability](Levi/JStability.lean) — Exclusion persists for homogeneous forms close to Jouanolou

Direct project dependencies: [JDirections](Levi/JDirections.lean), [JCritical](Levi/JCritical.lean), [JMinimizer](Levi/JMinimizer.lean), [SmoothRealize](Levi/SmoothRealize.lean)

`no_minima` (private) · `upper_regular` · `upper_trapped` · `stable_exclusion`

## [JUpperArc](Levi/JUpperArc.lean) — Stability of tangent arcs under a sequential upper limit

Direct project dependencies: [JViability](Levi/JViability.lean), [JNear](Levi/JNear.lean)

`line_arc` (private) · `line_slope` (private) · `segment_distance` · `nearest_limit` (private) · `upper_arc`

## [JVertex](Levi/JVertex.lean) — Entry from a vertex of the coordinate triangle

Direct project dependencies: [JViability](Levi/JViability.lean)

`scaled_limit` (private) · `angle_limit` (private) · `sector_of_vertex_trajectory` · `vertex_entry`

## [JViability](Levi/JViability.lean) — From tangent arcs to a trajectory inside the closed cone

Direct project dependencies: [JBase](Levi/JBase.lean)

`contDiff_field` · `Trapped.arc_at` · `near_nearest` (private) · `Trapped.distance_slope` · `Trapped.follows` · `Trapped.viable`

## [JZero](Levi/JZero.lean) — Meeting a coordinate line from first-order tangency

Direct project dependencies: [JBase](Levi/JBase.lean)

`Trapped.ratio_max` (private) · `Trapped.ratio_critical` (private) · `Trapped.has_zero` · `cyc_trans` (private) · `cyc_ne` (private) · `cyc_J` (private) · `Trapped.cyclic` (private) · `Trapped.vertex` (private) · `Trapped.line_or_vertex`

## [JetCoefficient](Levi/JetCoefficient.lean) — Formal change of center and the analytic truncated substitution

`stabilize` · `low_const` · `full_const` · `lead` · `slope_eq` · `slope_const` · `slope_sub` · `coefficient` · `iff_sum` · `of_analytic` · `unique` · `center` · `first` · `const` · `add` · `mul` · `pow` · `low_series` · `inv` · `div` · `slope_deriv` · `slope_expansion` · `vertical` · `slope_factor` · `partial_sum` · `coefficient` · `included_coefficient`

## [JetRadius](Levi/JetRadius.lean) — Chart estimates for Lemma 7.2

Direct project dependencies: [Jets](Levi/Jets.lean)

`disk_scales` (private) · `truncated_bound` · `isLUB` · `radius` · `truncated_bound_centered` · `Recenter.bound`

## [JetSlices](Levi/JetSlices.lean) — Holomorphic dependence of the moving jets on the plaque variable

Direct project dependencies: [MovingJet](Levi/MovingJet.lean)

`deriv_vertical` (private) · `deriv_horizontal` (private) · `transversePartial_smooth` · `transversePartial_holomorphic` · `rawSlice_regular` (private) · `movingJet_joint_smooth` · `movingJet_holomorphic` · `plaqueSlope_smooth` · `plaqueSlope_holomorphic` · `graphJet_holomorphic` · `graphJet_transport` · `graphJet_zero_center`

## [JetSubstitution](Levi/JetSubstitution.lean) — Inverse substitution in the transverse variable, §7.2

Direct project dependencies: [JetCoefficient](Levi/JetCoefficient.lean), [FiniteTransport](Levi/FiniteTransport.lean), [SlopeBounds](Levi/SlopeBounds.lean), [MovingJet](Levi/MovingJet.lean)

`derivative_low` (private) · `compose_center` · `coeff_mul_of_eq` (private) · `derivative_compose` · `derivative_unit` (private) · `derivative_revert` · `revert_center` · `mul_along` (private) · `compose_revert` · `revert_compose` · `compose_bijective` · `smoothSeries_center` · `displacement_center` · `displacement_first` · `smoothSeries_deriv` · `smoothSeries_congr` · `smoothSeries_add` · `smoothSeries_mul` · `along_smoothSeries` · `movingJet_revert` · `movingJet_iff` · `eq_coeff_of_contact` · `MatrixJet.included` · `formal_of_contact` · `Compatible.of_transverse` · `Compatible.of_contact` · `contact_to_compatible` (private) · `ContactCharts.uniform` · `MovingContact.uniform`

## [Jets](Levi/Jets.lean) — Transverse jets (Part IV, pp. 4–5 and Part VI, pp. 9–10)

`transition_bound` · `absorb` · `exists_uniform_radius` · `analytic_series` · `Transport.derivative` · `Transport.difference` · `Transport.identify` · `Transport.local_extension` · `scaled_cauchy` · `analytic_from_charts`

## [Jouanolou](Levi/Jouanolou.lean) — No exceptional minimal set for Jouanolou foliations on the projective plane

Direct project dependencies: [JExclusion](Levi/JExclusion.lean), [JSectorEntry](Levi/JSectorEntry.lean), [JForm](Levi/JForm.lean), [Targets](Levi/Targets.lean)

`no_line_trapped` · `no_exceptional` · `leaf_closure` · `no_regular_compact` · `no_smooth_tangent`

## [KernelField](Levi/KernelField.lean) — Extending a vector in the kernel of a projective form

Direct project dependencies: [JNear](Levi/JNear.lean)

`kernel_field`

## [Lattice](Levi/Lattice.lean) — A relatively dense set of values for cosh

`real_lattice_pos` (private) · `real_lattice` (private) · `lattice`

## [LeafCount](Levi/LeafCount.lean) — Countable transverse traces of individual leaves

Direct project dependencies: [FlowBox](Levi/FlowBox.lean)

`saturated_of_subcover` · `countable_box_cover` · `countable_image_local` · `countable_trace_fiber` · `countable_enlarge` (private) · `countable_leaf_trace` · `single_of_countable_trace` · `compactLeaf_of_isCompact` · `uncountable_trace` · `avoids_countable_leaves`

## [LeafPath](Levi/LeafPath.lean) — Flow-box leaves are covered by paths tangent to the homogeneous form

Direct project dependencies: [TangentPath](Levi/TangentPath.lean), [GermDarboux](Levi/GermDarboux.lean)

`go_back` (private) · `two_way` (private) · `near_plaque` (private) · `Presents.path_saturated` · `Presents.leaf_subset_path`

## [LeafSection](Levi/LeafSection.lean) — Distinct leaves in an exceptional set and its projective sections

Direct project dependencies: [LeafCount](Levi/LeafCount.lean), [CountableSection](Levi/CountableSection.lean), [RealDense](Levi/RealDense.lean)

`Presents.leaf_not_compact` · `Presents.leaf_not_closed` · `Presents.dense_after_leaves` · `Presents.closure_of_countably_many_leaves` · `Presents.isolated_plaque_section` · `Presents.countable_leaf_section` · `Presents.section_after_leaves`

## [Least](Levi/Least.lean) — A least-degree equation of a minimal set is irreducible

Direct project dependencies: [Retain](Levi/Retain.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`ev_scale` · `scale_ne` · `scale_monomial` · `homogeneous_of_width_zero` · `homogeneous_factors` · `unit_of_degree_zero` · `closed_locus` · `mk_locus` · `plaque_in_locus` · `locus_of_patch` · `vanishing_factor` · `LiftedBoxes.least`

## [LengthLimit](Levi/LengthLimit.lean) — Separating the zeroth-order estimates from uniformization

Direct project dependencies: [ManuscriptGluing](Levi/ManuscriptGluing.lean), [CoveringDisks](Levi/CoveringDisks.lean)

`CoveredTransversals.lifting` · `lower_of_density_limit` · `error_zero` · `length_ratio` · `length_growth` · `length_not_integrable`

## [LiftLimit](Levi/LiftLimit.lean) — Closedness of the disk lifting condition

Direct project dependencies: [ExtremalDisk](Levi/ExtremalDisk.lean), [OverlapGradient](Levi/OverlapGradient.lean)

`limit_lift` · `DiskAt.shrink_translate` · `lifts_of_ultralimit`

## [LimitEnergy](Levi/LimitEnergy.lean) — Proposition 4.2, passage to the limit in (4.1) and (4.2)

Direct project dependencies: [ProjectiveBarriers](Levi/ProjectiveBarriers.lean)

`Exhaustion.corrected`

## [LineGerm](Levi/LineGerm.lean) — Projective conormal directions near the smooth hypersurface

Direct project dependencies: [LocalSlope](Levi/LocalSlope.lean), [GermGlue](Levi/GermGlue.lean), [Smooth](Levi/Smooth.lean)

`LineAt.congr` · `target` · `back` · `tends` · `local_hol` · `unique` · `glue_lines`

## [LineZero](Levi/LineZero.lean) — Singularities on invariant projective lines

`zero_in_two_charts` · `line_vectors` · `homogeneous_zero` · `zero_on_line`

## [LinearCases](Levi/LinearCases.lean) — Invariant lines for foliations of degree one

`symmetric_derivative` · `euler` · `expand` (private) · `expand_form` (private) · `alternating` (private) · `pencil_hol` (private) · `eigenform` · `invariant_linear` · `radial_diff` (private) · `skew` (private) · `linear_presentation` · `invariant_degree_one` · `degree_zero_coeff` · `pencil_presentation` · `annihilator` (private) · `invariant_degree_zero`

## [LinearExhaustion](Levi/LinearExhaustion.lean) — Linking linear Dirichlet iteration to the exhaustion argument

Direct project dependencies: [InteriorExhaustion](Levi/InteriorExhaustion.lean)

`compact` · `fixed` · `family` · `corrected`

## [LipschitzIntegral](Levi/LipschitzIntegral.lean) — Stokes for locally Lipschitz compactly supported functions

`lipschitz_of_compact` · `integral_lip_direction`

## [LocalAffine](Levi/LocalAffine.lean) — Holomorphic flow boxes on an arbitrary open subset of the projective plane

Direct project dependencies: [LocalCovector](Levi/LocalCovector.lean), [ProjectiveClosure](Levi/ProjectiveClosure.lean)

`HolomorphicBoxes.cone` · `HolomorphicBoxes.lift`

## [LocalBoxEnergy](Levi/LocalBoxEnergy.lean) — Plaque energy from local divergence presentations

Direct project dependencies: [FrameField](Levi/FrameField.lean)

`BoxDivergence.localDivergence` · `LocalDivergence.controlsGradient` · `Background.local_energies`

## [LocalCompare](Levi/LocalCompare.lean) — Independence of the projective conormal from a box and a lift

Direct project dependencies: [LocalCovector](Levi/LocalCovector.lean)

`scaled_coeff` (private) · `ConeAtlas.coeff_point`

## [LocalContactReduction](Levi/LocalContactReduction.lean) — Localizing the moving-center estimates in §7

Direct project dependencies: [ContactReduction](Levi/ContactReduction.lean)

`GraphView.inner_box` · `local_contact_of_contact` · `preparation_of_local_contact` · `extension_of_local_contact`

## [LocalCovector](Levi/LocalCovector.lean) — Covectors of holomorphic first integrals on the affine cone

Direct project dependencies: [ProjectiveTools](Levi/ProjectiveTools.lean)

`coeffT_apply` · `ConeAtlas.transverse` · `ConeAtlas.coeff_analytic` · `LiftedBoxes.sectionThrough` · `ConeAtlas.coeff_ne`

## [LocalDirects](Levi/LocalDirects.lean) — Tangent discs from plaques of a directed holomorphic atlas

Direct project dependencies: [LocalTangent](Levi/LocalTangent.lean), [LocalCovector](Levi/LocalCovector.lean)

`LiftedBoxes.plaqueDisc` · `Directs.tangentDiscs`

## [LocalEquation](Levi/LocalEquation.lean) — A local real algebraic criterion for a global invariant curve

Direct project dependencies: [GermDarboux](Levi/GermDarboux.lean), [CountableCover](Levi/CountableCover.lean)

`eval_conjugate` (private) · `countableRealCover_of_not_dense` · `Presents.invariant_of_countable_germ` · `Presents.invariant_of_local_cover` · `Presents.invariant_iff_local_cover` · `Presents.closures_of_local_cover`

## [LocalEta](Levi/LocalEta.lean) — The local lift of the plaque differential in §6

Direct project dependencies: [ProjectiveLift](Levi/ProjectiveLift.lean)

`eta_horizontal` · `etaExterior_apply` · `etaExterior_swap` · `etaExterior_self` · `etaExterior_le` · `eta_lift` · `eta_smooth`

## [LocalField](Levi/LocalField.lean) — The holomorphic line field of a local projective atlas

Direct project dependencies: [LocalCovector](Levi/LocalCovector.lean), [LineGerm](Levi/LineGerm.lean)

`CoordField.annihilate` · `CoordField.incident` · `CoordField.at_section` (private) · `CoordField.line`

## [LocalGluing](Levi/LocalGluing.lean) — Local expansion in §3, equations (3.1) and (3.6)

Direct project dependencies: [BoxComparison](Levi/BoxComparison.lean)

`total_nonneg` · `total_small` · `value_zero` · `length_limit` · `lower` · `growth`

## [LocalObstruction](Levi/LocalObstruction.lean) — A local obstruction near a compact set

Direct project dependencies: [ExtensionCriteria](Levi/ExtensionCriteria.lean), [ManuscriptFlow](Levi/ManuscriptFlow.lean), [LocalRegular](Levi/LocalRegular.lean), [LocalSaturated](Levi/LocalSaturated.lean), [LocalDirects](Levi/LocalDirects.lean), [TenGlobal](Levi/TenGlobal.lean)

`noCompactTangentDiscs` · `Directs.noRegularCompact`

## [LocalRegular](Levi/LocalRegular.lean) — Regularity on an open set of matching projective directions

Direct project dependencies: [DirectionAgreement](Levi/DirectionAgreement.lean)

`MatchesOn.regular`

## [LocalSaturated](Levi/LocalSaturated.lean) — Tangent analytic discs force saturation

Direct project dependencies: [LocalTangent](Levi/LocalTangent.lean), [LocalAffine](Levi/LocalAffine.lean), [BoxSmooth](Levi/BoxSmooth.lean), [Retain](Levi/Retain.lean), [DirectionAgreement](Levi/DirectionAgreement.lean)

`Presents.holomorphicBoxes` · `transverse_const` (private) · `ConeAtlas.plaque_germ` · `TangentDiscs.regularCompact`

## [LocalSlope](Levi/LocalSlope.lean) — Slope reconstruction from real overlap identities and uniqueness

Direct project dependencies: [GraphExtension](Levi/GraphExtension.lean), [JetSubstitution](Levi/JetSubstitution.lean)

`Graph.from_real_charts` · `Graph.eq_germ`

## [LocalStokes](Levi/LocalStokes.lean) — Compact-support Stokes in real dimension four

Direct project dependencies: [Integration](Levi/Integration.lean), [LipschitzIntegral](Levi/LipschitzIntegral.lean)

`divergence_continuous` · `divergence_support` · `euclidean` · `euclidean_lip` · `exactIntegral` · `Decomposition.exactIntegral` · `contraction` (private) · `divergence_product` · `Piece.Localizes.derivative` · `Partition.exactIntegral`

## [LocalTangent](Levi/LocalTangent.lean) — Local projective directions and invariant compact sets

Direct project dependencies: [ProjectiveClosure](Levi/ProjectiveClosure.lean), [LineGerm](Levi/LineGerm.lean)

`TangentDiscs.discs`

## [Localization](Levi/Localization.lean) — Localization at a deleted point, using the extremal disk definition

Direct project dependencies: [Transverse](Levi/Transverse.lean)

`unit_primitive` · `norm_difference` (private) · `half_plane` · `disk_log_aux` (private) · `disk_log` · `puncture_estimate` · `has_disk` (private) · `shifted` (private) · `bounded` (private) · `radius_pos` · `diskDensity_pos` · `puncture_lower` · `deleted_norm` (private) · `diskDensity_blowup` · `eventually_maps_subdisk` · `diskDensity_mono` · `restrict_radius` (private) · `disk_localization` · `diskDensity_contraction` · `diskDensity_pullback` · `disk_overlap_log` · `DiskAt.density`

## [LogModel](Levi/LogModel.lean) — Local form of the reference logarithm

Direct project dependencies: [MetricExpansion](Levi/MetricExpansion.lean)

`smooth_offset` · `log_model`

## [LogProfile](Levi/LogProfile.lean) — A scalar cutoff adapted to the punctured disk

`log8_lower` (private) · `logProfile_range` · `logProfile_limit` · `logProfile_zero` · `profile_deriv` (private) · `logProfile_local`

## [LowDegree](Levi/LowDegree.lean) — Degree zero and degree one in the projective plane

Direct project dependencies: [ProjectiveClosure](Levi/ProjectiveClosure.lean), [LinearCases](Levi/LinearCases.lean)

`Form.low_degree` · `Presents.low_degree` · `Presents.no_regular_compact_low_degree` · `Presents.no_exceptional_low_degree` · `Presents.leaf_closure_low_degree` · `Presents.no_levi_flat_low_degree`

## [LowerBarrier](Levi/LowerBarrier.lean) — Proposition 4.2. The smooth lower and upper barriers

Direct project dependencies: [Dirichlet](Levi/Dirichlet.lean)

`smooth_truncation` · `smooth_cutoff_mass` · `smooth_forcing` · `bound_from_collar` · `lower_ratio` · `lower_barrier` · `smooth_upper_forcing` · `upper_barrier` · `paired_barriers`

## [Manuscript](Levi/Manuscript.lean) — Logical status of the two main theorems

Direct project dependencies: [LimitEnergy](Levi/LimitEnergy.lean), [Neighborhood](Levi/Neighborhood.lean), [DirectionAgreement](Levi/DirectionAgreement.lean)

`residual` · `normal_square` · `proposition_2_2_of_steps` · `minimal_of_construction` · `construction_iff_minimal` · `theoremA_of_construction` · `extension_of_steps` · `theoremB_of_steps`

## [ManuscriptA](Levi/ManuscriptA.lean) — Theorem A of the manuscript. Reduction, local area and the final integral

Direct project dependencies: [FSMass](Levi/FSMass.lean), [Combined](Levi/Combined.lean), [InfiniteArea](Levi/InfiniteArea.lean), [Targets](Levi/Targets.lean)

`Presents.witness_of_leaf` · `trace_disk` · `transverse_open_of_witness` · `area_of_witness` · `Presents.infinite_area_of_leaf` · `final_integral` · `square_nonpos`

## [ManuscriptBundle](Levi/ManuscriptBundle.lean) — Leaf closures and exceptional minimal sets in the projective plane

Direct project dependencies: [BundleIntegral](Levi/BundleIntegral.lean), [PathCriterion](Levi/PathCriterion.lean)

`Presents.noWitness` · `Presents.noRegularCompact` · `Presents.closure_hits` · `Presents.noExceptional` · `Presents.hitsSingularities` · `minimalSetConjecture` · `Presents.noSmoothTangent` · `SmoothLeviFlat.not_extends` · `theoremA` · `theoremB_of_extension` · `theoremB_of_contact_germs`

## [ManuscriptCollar](Levi/ManuscriptCollar.lean) — A local obstruction to extension in Theorem B

Direct project dependencies: [ExtensionCriteria](Levi/ExtensionCriteria.lean), [ManuscriptFlow](Levi/ManuscriptFlow.lean)

`SmoothLeviFlat.not_global_match` (private) · `SmoothLeviFlat.no_matching_patch` · `SmoothLeviFlat.no_slope_germs` · `one_slope_of_meromorphic` · `proposition_7_1_of_preparation` · `theoremB_of_collar_and_one_slope` · `theoremB_of_local_contact_and_one_slope`

## [ManuscriptConclusion](Levi/ManuscriptConclusion.lean) — The two conclusions in the complex projective plane

Direct project dependencies: [ManuscriptLocal](Levi/ManuscriptLocal.lean), [ManuscriptSmooth](Levi/ManuscriptSmooth.lean)

`both_conjectures` · `both_local`

## [ManuscriptExtension](Levi/ManuscriptExtension.lean) — Reduction of Theorem B to one slope, using Proposition 7.1

Direct project dependencies: [HolomorphicCollar](Levi/HolomorphicCollar.lean), [ManuscriptCollar](Levi/ManuscriptCollar.lean)

`theoremB_of_one_slope`

## [ManuscriptFS](Levi/ManuscriptFS.lean) — From a missed singular locus through the analytic estimates in §6

Direct project dependencies: [PlaqueCompact](Levi/PlaqueCompact.lean), [EtaEnergy](Levi/EtaEnergy.lean), [FSCorrection](Levi/FSCorrection.lean), [FSDivergence](Levi/FSDivergence.lean), [GreenDirichlet](Levi/GreenDirichlet.lean), [GreenTransfer](Levi/GreenTransfer.lean), [ConeJets](Levi/ConeJets.lean)

`lemma_3_3` · `lemma_4_1` · `proposition_5_2` · `compact_5_2` · `corrected_energies` · `equation_6_6` · `realized` · `proposition_2_2` · `Presents.fs_of_leaf` · `minimal_of_section_six` · `section_six_iff_minimal` · `theoremA_of_section_six` · `theoremB_of_section_six`

## [ManuscriptFlow](Levi/ManuscriptFlow.lean) — Theorem A for a homogeneous form with no atlas supplied

Direct project dependencies: [StraightFlow](Levi/StraightFlow.lean), [StraightProjective](Levi/StraightProjective.lean), [StraightAffine](Levi/StraightAffine.lean), [StraightAtlas](Levi/StraightAtlas.lean)

`Form.hasPresentation` · `Form.hitsSingularities` · `Form.closure_contains_zero` · `Form.noSmoothTangent` · `straightening` · `theoremA_paths` · `theoremB_of_contact_and_extension`

## [ManuscriptGluing](Levi/ManuscriptGluing.lean) — The reference metric in the two reductions

Direct project dependencies: [Gluing](Levi/Gluing.lean), [ModelEnergy](Levi/ModelEnergy.lean), [ContactReduction](Levi/ContactReduction.lean)

`local_energy` · `lemma_3_3` · `lemma_4_1` · `barriers` · `Presents.reference_of_leaf` · `minimal_of_inputs` · `inputs_iff_minimal` · `theoremA_of_inputs` · `theoremB_of_inputs`

## [ManuscriptLocal](Levi/ManuscriptLocal.lean) — Theorem A for holomorphic flow boxes in ordinary affine coordinates

Direct project dependencies: [LocalAffine](Levi/LocalAffine.lean), [LocalCompare](Levi/LocalCompare.lean), [LocalField](Levi/LocalField.lean), [LocalObstruction](Levi/LocalObstruction.lean)

`ConeAtlas.exists_field` · `CoordField.directs` · `HolomorphicBoxes.noRegularCompact` · `HolomorphicBoxes.noExceptional` · `Manuscript.theoremA_local`

## [ManuscriptProgress](Levi/ManuscriptProgress.lean) — The remaining geometric and elliptic constructions

Direct project dependencies: [ProjectiveLift](Levi/ProjectiveLift.lean), [ShiftedDomain](Levi/ShiftedDomain.lean), [LocalContactReduction](Levi/LocalContactReduction.lean), [ClearedSlope](Levi/ClearedSlope.lean), [MatchesPropagation](Levi/MatchesPropagation.lean), [SlopePatch](Levi/SlopePatch.lean)

`proposition_4_2` · `realized_of_forms` · `proposition_2_2` · `minimal_of_projective` · `projective_iff_minimal` · `theoremA_of_projective` · `theoremB_of_projective` · `globalization_of_germs` · `smooth_of_germs` · `theoremB_of_germs`

## [ManuscriptSmooth](Levi/ManuscriptSmooth.lean) — Theorem B for smooth Levi-flat hypersurfaces

Direct project dependencies: [ManuscriptExtension](Levi/ManuscriptExtension.lean), [RationalSlope](Levi/RationalSlope.lean), [RealPlaque](Levi/RealPlaque.lean)

`theoremB` · `smoothNonexistence` · `noSmoothLeviFlat` · `noRealPlaqueLeviFlat`

## [MatchesPropagation](Levi/MatchesPropagation.lean) — Propagation of a projective conormal identity

Direct project dependencies: [DirectionAgreement](Levi/DirectionAgreement.lean)

`continue_in_ball` (private) · `agrees_iff` (private) · `MatchesOn.propagate`

## [MetricExpansion](Levi/MetricExpansion.lean) — The product expansion from the background geometry

Direct project dependencies: [Background](Levi/Background.lean), [MixedCoefficients](Levi/MixedCoefficients.lean)

`smooth_log` · `sum_reaction` (private) · `curvature_formula`

## [Minimal](Levi/Minimal.lean) — The topological reduction in Part V, pp. 1–2

`singular_closed` · `step_symm` · `step_leaf` · `self_leaf` · `leaf_symm` · `leaf_trans` · `regular_of_leaf` · `leaf_eq` · `leaf_saturated` · `saturated_of_step` · `saturated_compl` · `product_form` · `saturated_interior` · `saturated_closure` · `saturated_frontier` · `exists_exceptional` · `closure_leaf_eq` · `frontier_eq` · `interior_empty` · `trace_open` · `trace_compl` · `trace_relatively_closed` · `trace_empty_interior` · `trace_nowhere_dense` · `accumulation_of_not_isolated` · `isolated_change` · `single_plaque_propagates` · `leaf_eq_of_single_plaque` · `compactLeaf_of_single_plaque` · `perfect_trace` · `exceptional_witness` · `regular_compact_of_leaf` · `no_exceptional_iff` · `closure_meets_singular`

## [MixedCoefficients](Levi/MixedCoefficients.lean) — Local control of coefficients in the product rule

`mixed_coefficients`

## [ModelEnergy](Levi/ModelEnergy.lean) — Energy and derivative limits for the actual logarithmic error

Direct project dependencies: [LogModel](Levi/LogModel.lean), [BoxGluedEnergy](Levi/BoxGluedEnergy.lean), [BoxSmooth](Levi/BoxSmooth.lean)

`chartWeights_smooth` · `chart_eq` · `energy` · `chart_eq_along` · `leaf_zero` · `gradient_zero`

## [MovingJet](Levi/MovingJet.lean) — The moving transverse coefficients of §7

Direct project dependencies: [Jets](Levi/Jets.lean)

`movingJet_zero` · `transverseDeriv_smooth` · `movingJet_smooth` · `movingJet_transport` · `movingJet_identify`

## [Neighborhood](Levi/Neighborhood.lean) — The neighborhood conclusion of Proposition 7.1 for adapted charts

Direct project dependencies: [LineGerm](Levi/LineGerm.lean), [SmoothFiniteGraph](Levi/SmoothFiniteGraph.lean)

`holomorphic` · `local_extension` · `Prepared.extend`

## [NineAxes](Levi/NineAxes.lean) — Variation of the transverse disk under normalized changes of chart

Direct project dependencies: [NineGauge](Levi/NineGauge.lean), [NineBounds](Levi/NineBounds.lean)

`line_regular` (private) · `dest_regular` (private) · `Z_regular` · `shifted_gauge` (private) · `Y_regular` · `axes_analytic`

## [NineBasic](Levi/NineBasic.lean) — Fixed compact graph patches and the change of slope

Direct project dependencies: [NineDefs](Levi/NineDefs.lean)

`shift_zero` · `continuous_shift` · `cont_pt` · `cont_loc` · `cont_slope` · `tr_eq` · `Strong.transAt` · `analytic_trans` · `line_zero`

## [NineBounds](Levi/NineBounds.lean) — Uniform holomorphic overlap bounds over compact families

Direct project dependencies: [CompatibleRadius](Levi/CompatibleRadius.lean)

`compact_tube` · `strict_margin` (private) · `strict_bound` (private) · `segment_bound` (private) · `uniform_bounds` · `uniform_event` (private) · `deriv_continuous`

## [NineContract](Levi/NineContract.lean) — Contraction of the recentered vertical coordinate

Direct project dependencies: [NineGauge](Levi/NineGauge.lean), [NineMatch](Levi/NineMatch.lean)

`dest_deriv` (private) · `Y_deriv` · `derivative_lt`

## [NineCover](Levi/NineCover.lean) — Closed graph boxes with a common finite subcover

Direct project dependencies: [NineInverse](Levi/NineInverse.lean), [NineBasic](Levi/NineBasic.lean), [NineStrong](Levi/NineStrong.lean)

`patch_at` (private) · `finite_cover_of_framed` · `patches`

## [NineDefs](Levi/NineDefs.lean) — Fixed graph charts, recentering and holomorphic normal weights in §7

Direct project dependencies: [NineWeight](Levi/NineWeight.lean), [LineGerm](Levi/LineGerm.lean)

## [NineDisks](Levi/NineDisks.lean) — Uniform plaque disks and compact families of recenterings

Direct project dependencies: [NineBounds](Levi/NineBounds.lean), [NineGauge](Levi/NineGauge.lean)

`disk_compact` · `valid_radius` · `disks` · `pairs_compact` · `pairs_admissible`

## [NineFinite](Levi/NineFinite.lean) — A single radius for a finite collection of compact transition families

Direct project dependencies: [NineBounds](Levi/NineBounds.lean)

`finite_uniform_bounds`

## [NineGauge](Levi/NineGauge.lean) — Gauge obtained by pairing the holomorphic conormal tensor with its central value

Direct project dependencies: [NineBasic](Levi/NineBasic.lean), [NineNormal](Levi/NineNormal.lean)

`gauge_zero` · `gauge_ne` · `gauge_cont` · `gauge_diff` · `gauge_analytic` · `gauge_lt` · `Match.dest_zero` · `Match.Z_zero` · `Match.Y_zero`

## [NineInverse](Levi/NineInverse.lean) — Smooth recovery of graph parameters near all centers

Direct project dependencies: [NineDefs](Levi/NineDefs.lean), [AdaptedGraph](Levi/AdaptedGraph.lean)

`invAt` (private) · `reader` (private) · `recover_near` · `good_near`

## [NineJet](Levi/NineJet.lean) — Normalized slope compatibility for recentered projective charts

Direct project dependencies: [NineJetContact](Levi/NineJetContact.lean), [NineDefs](Levi/NineDefs.lean)

`jets_analytic_at` · `ratio_analytic_center` (private) · `scaled_compatible`

## [NineJetContact](Levi/NineJetContact.lean) — Formal overlap identities from normalized graph coefficients

Direct project dependencies: [NineJetTransport](Levi/NineJetTransport.lean), [JetSubstitution](Levi/JetSubstitution.lean)

`ChartContact.ofScaled`

## [NineJetTransport](Levi/NineJetTransport.lean) — Transport for rescaled transverse displacements

Direct project dependencies: [SmoothFiniteGraph](Levi/SmoothFiniteGraph.lean)

`scaled_transport` (private) · `FiniteGraph.scaled` · `FiniteGraph.ofScaledMoving`

## [NineMatch](Levi/NineMatch.lean) — Formal compatibility on a matched pair of graph patches

Direct project dependencies: [NineBasic](Levi/NineBasic.lean), [NineOverlap](Levi/NineOverlap.lean), [NineJet](Levi/NineJet.lean)

`slope_ratio` (private) · `tr_center` (private) · `center` (private) · `scale_ne` · `slope` · `z_at_zero` (private) · `den_ne` · `curve_at` (private) · `after_arc` (private) · `compatible`

## [NineNormal](Levi/NineNormal.lean) — The normal tensor of a plaque graph

Direct project dependencies: [NineNormalCone](Levi/NineNormalCone.lean), [NineWeight](Levi/NineWeight.lean), [NineOverlapDiff](Levi/NineOverlapDiff.lean)

`normal_ne` · `normal_not_smul` · `paired_diff` (private) · `formula` (private) · `paired_at` (private) · `normal_cont` · `normal_hol` · `linear_covector` (private) · `normal_change`

## [NineNormalCone](Levi/NineNormalCone.lean) — Normal direction in homogeneous coordinates

Direct project dependencies: [NineDefs](Levi/NineDefs.lean), [ProjectiveTools](Levi/ProjectiveTools.lean)

`cone_analytic` · `cone_scale` (private) · `normal_at` · `localLift_eq` · `conVec_ne`

## [NineOverlap](Levi/NineOverlap.lean) — Equality of the slopes on overlapping smooth charts

Direct project dependencies: [NineOverlapDiff](Levi/NineOverlapDiff.lean), [NineDefs](Levi/NineDefs.lean)

`tr_center` (private) · `in_source` (private) · `tr_pt_cont` (private) · `tr_decomp` (private) · `scale_ne` (private) · `slope` (private) · `overlap`

## [NineOverlapDiff](Levi/NineOverlapDiff.lean) — Tangent vectors under changes of graph chart

Direct project dependencies: [LineGerm](Levi/LineGerm.lean)

`transverse_vanish` (private) · `disc_tangent` · `transition_diff` · `transition_left`

## [NinePhi](Levi/NinePhi.lean) — Regularity of the fractional linear change of slope

Direct project dependencies: [NineBasic](Levi/NineBasic.lean)

`line_cont` (private) · `through_line` (private) · `mid_eq` (private) · `mid_cont` (private) · `ratio_cont` (private) · `ratio_diff` (private) · `ratio_analytic` · `phi_reg`

## [NineSeries](Levi/NineSeries.lean) — Uniform control and recovery of the actual slope in a fixed graph

Direct project dependencies: [NineGauge](Levi/NineGauge.lean), [NineJet](Levi/NineJet.lean), [LocalContactReduction](Levi/LocalContactReduction.lean)

`series_continuousAt` (private) · `bounded_series` · `gauge_min` (private) · `graphJet_estimate` (private) · `extend_series`

## [NineStrong](Levi/NineStrong.lean) — Analytic adapted coordinates for the finite cover

Direct project dependencies: [NineDefs](Levi/NineDefs.lean), [ContactReduction](Levi/ContactReduction.lean)

`shear_coordinate` (private) · `adjusted_hol` (private) · `adjusted_inv_hol` (private) · `framed`

## [NineSystem](Levi/NineSystem.lean) — Uniform transverse charts from a finite atlas of fixed graphs

Direct project dependencies: [NineAxes](Levi/NineAxes.lean), [NineContract](Levi/NineContract.lean), [NineDisks](Levi/NineDisks.lean), [NineFinite](Levi/NineFinite.lean), [NinePhi](Levi/NinePhi.lean), [NineSeries](Levi/NineSeries.lean)

`compatible_axis` · `centered_zero` · `centered_hol` · `centered_bound` · `get_bounds` · `family_eq` · `family_at` · `make_switch` · `choose_switch` · `centered_charts` · `uniform_series`

## [NineWeight](Levi/NineWeight.lean) — A strictly contracting holomorphic normal factor

Direct project dependencies: [ProjectiveTools](Levi/ProjectiveTools.lean)

`len_nonneg` · `len_pos` · `len_smul` · `pair_self` (private) · `pair_conj` (private) · `pair_smul` (private) · `pair_sub` (private) · `factor_self` · `norm_factor_lt` · `tensor_ne` · `tensor_not_proportional` · `tensor_not_smul` · `continuous_len` · `continuousAt_factor` · `analyticAt_factor` · `differentiable_factor` · `analyticAt_tensor` · `differentiable_tensor` · `continuous_tensor`

## [NoEquation](Levi/NoEquation.lean) — Obstruction to equations on regular compact saturated sets

Direct project dependencies: [Gradient](Levi/Gradient.lean), [Dependence](Levi/Dependence.lean), [Retain](Levi/Retain.lean), [EntirePolynomial](Levi/EntirePolynomial.lean)

`Form.vector_hom` · `Form.diff` · `Form.analytic` · `Presents.proportional` · `Presents.no_small_equation` · `Presents.no_equation` · `Presents.critical`

## [NonlinearApprox](Levi/NonlinearApprox.lean) — Uniform approximation for a nonlinear shifted projective equation

Direct project dependencies: [ShiftStability](Levi/ShiftStability.lean), [ShiftApprox](Levi/ShiftApprox.lean)

`nonlinear_approx`

## [OverlapGradient](Levi/OverlapGradient.lean) — First derivatives of transverse overlap errors

Direct project dependencies: [Localization](Levi/Localization.lean)

`in_disk` (private) · `dslope_second` (private) · `DiskAt.second_estimate` · `chart_derivative` (private) · `chart_op_norm` (private) · `shift_lt` (private) · `shift_ne` (private) · `shift_disk` (private) · `shift_deriv` (private) · `shift_symm` (private) · `LiftsAtAllCenters.pullback` · `UniformizedAt.local_pullback` · `lift_log` (private) · `chartLog_diff` (private) · `descend_diff` (private) · `overlap_gradient_estimate` · `disk_overlap_gradient`

## [PartitionGerm](Levi/PartitionGerm.lean) — A local finite expansion of the reference metric

Direct project dependencies: [BoxPartition](Levi/BoxPartition.lean)

`BoxPartition.germ`

## [PathClosure](Levi/PathClosure.lean) — Intrinsic leaf closures throughout the coefficient neighbourhood

Direct project dependencies: [JResults](Levi/JResults.lean), [KernelField](Levi/KernelField.lean), [TangentPath](Levi/TangentPath.lean)

`Form.pathLeaf_invariant` · `PathInvariant.direction` · `Excludes.path_hit` · `Excludes.path_closure` · `stable_path_closure` · `orbit_subset_path` · `path_root`

## [PathCriterion](Levi/PathCriterion.lean) — The two notions of leaf agree at every regular point

Direct project dependencies: [LeafPath](Levi/LeafPath.lean), [PathLeaf](Levi/PathLeaf.lean), [PathClosure](Levi/PathClosure.lean), [LocalEquation](Levi/LocalEquation.lean)

`Presents.pathLeaf_eq` · `Presents.leaf_independent` · `Presents.no_exceptional_iff_paths` · `minimal_iff_paths` · `Presents.paths_of_local_cover` · `Presents.jouanolou_root`

## [PathLeaf](Levi/PathLeaf.lean) — Real tangent paths in projective leaves

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean)

`extend_at` (private) · `Presents.transverse_path` (private) · `Presents.leaf_of_path`

## [PenaltyBarrier](Levi/PenaltyBarrier.lean) — Uniform barriers for the penalized equations

Direct project dependencies: [PenaltyData](Levi/PenaltyData.lean), [ApproxMean](Levi/ApproxMean.lean)

`penalty_lower` (private) · `penalty_upper` (private) · `lap_bound` (private) · `penalty_barriers`

## [PenaltyData](Levi/PenaltyData.lean) — Continuous truncations of coefficients on the complement

Direct project dependencies: [FSBarriers](Levi/FSBarriers.lean)

`Mask.zero` · `Mask.mul` · `masks`

## [PenaltyEnergy](Levi/PenaltyEnergy.lean) — Uniform energy estimate for smooth penalized approximations

Direct project dependencies: [PenaltyData](Levi/PenaltyData.lean), [ConeGreen](Levi/ConeGreen.lean), [ConeRealChain](Levi/ConeRealChain.lean)

`masked_absorption` (private) · `penalty_point` (private) · `penalty_energy`

## [PenaltyFatou](Levi/PenaltyFatou.lean) — Passing the masked energy estimate to the limit

Direct project dependencies: [PenaltySequence](Levi/PenaltySequence.lean)

`ApproxFamily.corrected`

## [PenaltySequence](Levi/PenaltySequence.lean) — Smooth approximate solutions with uniform bounds

Direct project dependencies: [PenaltyBarrier](Levi/PenaltyBarrier.lean), [PenaltyEnergy](Levi/PenaltyEnergy.lean), [DampedEquation](Levi/DampedEquation.lean)

`penalty_sequence`

## [Pencil](Levi/Pencil.lean) — An explicit global presentation

Direct project dependencies: [ProjectiveClosure](Levi/ProjectiveClosure.lean), [Reduced](Levi/Reduced.lean)

`order_hol` · `move_hol` · `move_inv_hol` · `target` · `source` · `aff` · `overlap` · `ratio` · `trans` · `regular` · `eval` · `numerical` · `presents` · `invariant` · `no_exceptional` · `closure_singular` · `regular_example` · `vertex_ne` · `singular` · `reduced` · `vertex_mem_closure` · `no_levi_flat`

## [PencilAnalyticBoxes](Levi/PencilAnalyticBoxes.lean) — Complexifying the tangent plaques of a flattened hypersurface

Direct project dependencies: [PencilAnalyticPatch](Levi/PencilAnalyticPatch.lean), [PencilRealBoxes](Levi/PencilRealBoxes.lean), [SmoothRealize](Levi/SmoothRealize.lean), [StraightProjective](Levi/StraightProjective.lean)

`real_constant` (private) · `extend_transverse` · `point_lift` · `lift_hol` · `lift_immersion` · `tangent` · `plaque_pairing_analytic` · `AnalyticLeviFlat.boxes`

## [PencilAnalyticConclusion](Levi/PencilAnalyticConclusion.lean) — Nonexistence by hyperbolic cone metrics on a pencil

Direct project dependencies: [PencilFinal](Levi/PencilFinal.lean), [PencilAnalyticRegular](Levi/PencilAnalyticRegular.lean), [PencilAnalyticSmooth](Levi/PencilAnalyticSmooth.lean), [PencilSurvivorSeparation](Levi/PencilSurvivorSeparation.lean), [PencilExtension](Levi/PencilExtension.lean)

`no_invariant_analytic` · `no_analytic_levi_flat`

## [PencilAnalyticCurve](Levi/PencilAnalyticCurve.lean) — Holomorphic straightening of a real analytic plane curve

Direct project dependencies: [PencilCurveExtension](Levi/PencilCurveExtension.lean)

`curve_complement` (private) · `curve_parameter` (private) · `straighten_real_curve`

## [PencilAnalyticPatch](Levi/PencilAnalyticPatch.lean) — Holomorphic flattenings of a real hypersurface in the projective plane

Direct project dependencies: [Smooth](Levi/Smooth.lean)

## [PencilAnalyticRegular](Levi/PencilAnalyticRegular.lean) — An invariant real slice avoids the singularities of a reduced foliation

Direct project dependencies: [PencilAnalyticBoxes](Levi/PencilAnalyticBoxes.lean), [PencilBoxTransverse](Levi/PencilBoxTransverse.lean), [ReducedExtension](Levi/ReducedExtension.lean)

`RealBoxes.regular`

## [PencilAnalyticSlice](Levi/PencilAnalyticSlice.lean) — Holomorphic submersions from analytic equations and saturation

Direct project dependencies: [PencilAnalyticTransversal](Levi/PencilAnalyticTransversal.lean), [PencilAnalyticCurve](Levi/PencilAnalyticCurve.lean), [PencilSubmersionBase](Levi/PencilSubmersionBase.lean), [Targets](Levi/Targets.lean)

`AnalyticHypersurface.submersion_of_atlas` · `AnalyticHypersurface.submersion`

## [PencilAnalyticSmooth](Levi/PencilAnalyticSmooth.lean) — Holomorphic flattenings give smooth Levi-flat charts

Direct project dependencies: [PencilAnalyticPatch](Levi/PencilAnalyticPatch.lean)

`transverse` (private) · `AnalyticLeviFlat.smooth`

## [PencilAnalyticTransversal](Levi/PencilAnalyticTransversal.lean) — Restriction of a regular analytic equation to a transversal

Direct project dependencies: [PencilDefining](Levi/PencilDefining.lean), [BoxSmooth](Levi/BoxSmooth.lean)

`plaque_membership` (private) · `vertical_regular` (private) · `transverse_submersion` (private) · `AnalyticHypersurface.transversal`

## [PencilAngle](Levi/PencilAngle.lean) — Cone angles and boundary length in the fiber metric

`continuous_factor` (private) · `circle_length` (private) · `ray_length` (private) · `cone_angle` · `length_ge_log_drop` · `boundary_complete` · `complete_of_boundary_asymptotic`

## [PencilArcLength](Levi/PencilArcLength.lean) — Local holomorphic arclength coordinates

Direct project dependencies: [PencilStraightening](Levi/PencilStraightening.lean)

`scale_mem` (private) · `cont` (private) · `integ` (private) · `by_parts` (private) · `integral_deriv` (private) · `by_x` (private) · `radial_deriv` (private) · `reflect` (private) · `speed` (private) · `radial_conj` (private) · `radial_real` (private) · `normalize` · `arclength_straightening`

## [PencilArcs](Levi/PencilArcs.lean) — Covering the singular parameters on the pencil base

Direct project dependencies: [PencilGrid](Levi/PencilGrid.lean)

`mono` · `of_finite` · `union` · `finite_iUnion` · `of_lipschitz` · `of_contDiffOn` · `of_arcs` · `dense_compl`

## [PencilAssembly](Levi/PencilAssembly.lean) — The obstruction for a pencil of locally described metrics

Direct project dependencies: [PencilCritical](Levi/PencilCritical.lean), [PencilRegular](Levi/PencilRegular.lean), [PencilCenterGluing](Levi/PencilCenterGluing.lean), [PencilRecenter](Levi/PencilRecenter.lean), [PencilDiscriminant](Levi/PencilDiscriminant.lean)

`no_pencil_atlas` · `GenericCenter.no_atlas`

## [PencilBarriers](Levi/PencilBarriers.lean) — Harmonic barriers for the height exhaustions

Direct project dependencies: [PencilPoisson](Levi/PencilPoisson.lean), [PencilCriticalHeight](Levi/PencilCriticalHeight.lean)

`ExteriorDisc.barrier` (private) · `dominate` (private) · `barriers_of_discs` · `quadratic_remainder` (private) · `support` (private) · `represent` (private) · `exterior_of_level` · `barriers_of_regular` · `regular_heights` (private) · `regular_exhaustion`

## [PencilBoundary](Levi/PencilBoundary.lean) — Changes of topology in a pencil of transverse curves

Direct project dependencies: [PencilComparison](Levi/PencilComparison.lean), [PencilResidue](Levi/PencilResidue.lean), [FlatGradient](Levi/FlatGradient.lean), [Barrier](Levi/Barrier.lean)

`height_le` · `density_sq` (private) · `endKernels_arc` · `endKernels_inner` · `halfDiscLog_inner` · `equation_16` · `contactRadius_sq` · `contact_disc` · `contactError_fderiv` · `contact_bounds` · `contactDerivative_norm` (private) · `logHeight_eq` (private) · `logHeight_smooth` · `logHeight_lap` · `contact_source` (private) · `lap_add` (private) · `error_equation` (private) · `contact_derivative_bound` (private) · `derivative_limit` (private) · `lap_scaleProj` (private) · `planar_estimate` (private) · `contact_gradient` · `halfPlaneMap_hol` (private) · `halfPlaneMap_deriv` (private) · `halfPlaneMap_log` (private) · `upper_equation` (private) · `kernel_harmonic` (private) · `lower_equation` (private) · `lower_arc` (private) · `lower_continuous` (private) · `halfDiscLog_nonneg` (private) · `traces` (private) · `compared` · `uniform_estimate` · `derivative_tendsto` · `tendsto_B` · `has_limit` · `frame_limit`

## [PencilBoxTransverse](Levi/PencilBoxTransverse.lean) — The transverse derivative on a lifted plaque chart

Direct project dependencies: [PencilRealBoxes](Levi/PencilRealBoxes.lean)

`transverse_nonzero` · `point_injective`

## [PencilBranches](Levi/PencilBranches.lean) — Ordinary and exceptional branches at the distinguished parameter

Direct project dependencies: [PencilRegular](Levi/PencilRegular.lean)

`finite_hol` · `centered_hol` · `root_germ` · `AtCenter.simple_pencil` · `frame_continuous`

## [PencilCenterGluing](Levi/PencilCenterGluing.lean) — The coefficient in the exceptional chart

Direct project dependencies: [PencilBranches](Levi/PencilBranches.lean), [PencilSwitch](Levi/PencilSwitch.lean)

`derivative` (private) · `ordinary` (private) · `separate` (private) · `data_of_roots`

## [PencilChamber](Levi/PencilChamber.lean) — From chamber estimates to the regularity used in the variation formula

Direct project dependencies: [PencilQuotients](Levi/PencilQuotients.lean), [PencilRawPiece](Levi/PencilRawPiece.lean)

`QuotientBounds.limit` · `ChamberBounds.smooth_line` · `wir_real` (private) · `ChamberBounds.smooth_base` · `MixedRegular.combine` (private) · `ChamberBounds.mixed_gradient_of_second` · `ChamberBounds.mixed_gradient` · `Interior.of_second` · `smoothU` · `smoothZ` · `interior`

## [PencilChoice](Levi/PencilChoice.lean) — From the original homogeneous form to the centered obstruction

Direct project dependencies: [PencilSelection](Levi/PencilSelection.lean), [PencilRealCharts](Levi/PencilRealCharts.lean)

`RealBoxes.straighten` · `exists_obstructed_pencil`

## [PencilClusters](Levi/PencilClusters.lean) — Interior clusters at a change of topology

Direct project dependencies: [PencilFiber](Levi/PencilFiber.lean), [PencilSurvival](Levi/PencilSurvival.lean), [PencilLaplacian](Levi/PencilLaplacian.lean), [PencilTrace](Levi/PencilTrace.lean)

`compact_bound` (private) · `integral_limit` (private) · `tendsto_clusterTrace` · `fiberGradient_eq` · `fiberGradient_diff` · `fiberGradient_cone` · `gradient_limit` (private) · `curl_analytic` (private) · `analytic_on_disk` (private) · `continuous_integrands` · `term_moving` · `sum_moving` · `holCurl` (private) · `approaching` · `coeff_limits` (private) · `tends_to_trace` · `limit_solution` · `has_limit`

## [PencilCollarFlux](Levi/PencilCollarFlux.lean) — Rescaled gradient bounds for the variation flux

Direct project dependencies: [PencilSlices](Levi/PencilSlices.lean), [PencilBoundary](Levi/PencilBoundary.lean)

`mixed` (private) · `projected` (private) · `real_est` (private) · `complex_est` (private) · `potential_norm` (private) · `potential_diff` (private) · `Kpos` (private) · `log_eq` (private) · `positive` (private) · `potential_eq` (private) · `scaled` (private) · `equation` (private) · `first` (private) · `second` (private) · `disc_derivatives` · `Interior.regularBar_smooth` · `DiscControl.of_jets` · `resize` (private)

## [PencilCollarPair](Levi/PencilCollarPair.lean) — The homogeneous collar equation for both moving parameters

Direct project dependencies: [PencilMotionDensity](Levi/PencilMotionDensity.lean), [PencilSecant](Levi/PencilSecant.lean), [PencilHeight](Levi/PencilHeight.lean)

`collar_pair`

## [PencilCommonTrace](Levi/PencilCommonTrace.lean) — Limits with a common singular boundary term

Direct project dependencies: [PencilQuotients](Levi/PencilQuotients.lean), [PencilHeight](Levi/PencilHeight.lean)

`Profile.difference` (private) · `extract_profile` (private) · `moving_of_trace`

## [PencilCompact](Levi/PencilCompact.lean) — Interior compactness for the planar Liouville equation

Direct project dependencies: [PencilIteration](Levi/PencilIteration.lean), [PencilSurvival](Levi/PencilSurvival.lean), [FlatGradient](Levi/FlatGradient.lean), [GraphBootstrap](Levi/GraphBootstrap.lean), [GraphEquality](Levi/GraphEquality.lean), [DiagonalLimit](Levi/DiagonalLimit.lean)

`project` (private) · `lap_project` (private) · `gradient` · `BoundedTail.equi` (private) · `BoundedTail.atPoint` (private) · `BoundedTail.joint` (private) · `BoundedTail.reindex` (private) · `Joint.values` (private) · `Joint.uniform` (private) · `extract` · `graph` (private) · `smooth_limit` · `bounded` · `step` · `lap_limit` · `compact` · `smooth_coeff` (private) · `interior_compact` · `solution_compact` · `exhaustion_compact` · `ConeCollar.solve_of_linear` · `moving_gradient` · `Surviving.InteriorBounds.precompact`

## [PencilComparison](Levi/PencilComparison.lean) — Comparison for cone metrics on a bounded planar domain

Direct project dependencies: [Plane](Levi/Plane.lean), [DiskCurvature](Levi/DiskCurvature.lean)

`along_nonpos` (private) · `planarLap_at_max` · `planarLap_quadratic` · `planar_maximum` · `compact_positive_levels` · `cone_compare_compact` · `cone_compare` · `cone_unique` · `cone_log_lower` · `cone_lower_bound` · `cone_core_residual` · `cone_ordered_barriers` · `cone_truncation_bound`

## [PencilComplexCovector](Levi/PencilComplexCovector.lean) — A real analytic complex conormal from a defining equation

Direct project dependencies: [PencilDefining](Levi/PencilDefining.lean)

`complexCovector`

## [PencilConclusion](Levi/PencilConclusion.lean) — Hyperbolic cone metrics on a pencil of projective lines

Direct project dependencies: [PencilProjective](Levi/PencilProjective.lean), [PencilTrace](Levi/PencilTrace.lean), [PencilBoundary](Levi/PencilBoundary.lean)

`CriticalFiber.has_limit` · `no_cone_pencil`

## [PencilConstruction](Levi/PencilConstruction.lean) — Construct the ordinary metrics and isolate the variation problem

Direct project dependencies: [PencilSolved](Levi/PencilSolved.lean), [PencilSides](Levi/PencilSides.lean)

`GenericCenter.construct_pencil` · `solved_pencil_obstruction` · `cone_pencil_nonexistence`

## [PencilContact](Levi/PencilContact.lean) — The affine contribution of a real contact

Direct project dependencies: [PencilTransition](Levi/PencilTransition.lean), [PencilDivisor](Levi/PencilDivisor.lean), [PencilBoundary](Levi/PencilBoundary.lean)

`slope_analytic` · `root` · `simple` · `compare` · `tendsto` · `has_limit`

## [PencilContactLocus](Levi/PencilContactLocus.lean) — The real contact locus of the centered pencil

Direct project dependencies: [PencilDivisor](Levi/PencilDivisor.lean), [PencilNormalForm](Levi/PencilNormalForm.lean), [ProjectiveTools](Levi/ProjectiveTools.lean)

`contact_chart_ne` (private) · `compact_contactLocus` · `nonzero_horizontal` (private) · `RealStraightening.of_firstIntegral` · `compact_locus` · `compact_values` · `real_contact` · `values_eq_range` (private) · `arcs` · `thin`

## [PencilContinueEquation](Levi/PencilContinueEquation.lean) — Curvature in a moving bounded frame

Direct project dependencies: [PencilSolved](Levi/PencilSolved.lean)

`lap_sub₂` (private) · `localU_pull` · `local_at_inv` (private) · `point_cont` (private) · `local_equation` · `factor` (private) · `choose_chart` (private) · `local_change` (private) · `local_smooth`

## [PencilCount](Levi/PencilCount.lean) — Counting finite contacts on the exceptional pencil member

Direct project dependencies: [PencilDivisor](Levi/PencilDivisor.lean)

`reciprocal_eval` (private) · `opposite_chart` (private) · `degree_of_simple_infinity` (private) · `finite_roots_card` (private) · `finite_contact_zero` · `AtCenter.finite_degree` · `AtCenter.exact_finite_roots` · `AtCenter.affine_degree` · `AtCenter.exact_affine_roots`

## [PencilCover](Levi/PencilCover.lean) — Persistence of a cover of the tangency divisor

Direct project dependencies: [PencilDivisor](Levi/PencilDivisor.lean)

`reciprocal_continuous` (private) · `reciprocal_nonzero` (private) · `AtCenter.bounded_roots` · `AtCenter.cluster_roots_filter` · `AtCenter.cluster_roots` · `AtCenter.cover_roots`

## [PencilCriterion](Levi/PencilCriterion.lean) — An intermediate criterion for the cone proof

Direct project dependencies: [PencilParametric](Levi/PencilParametric.lean)

`metric_estimates_obstruction` · `cone_metric_criterion`

## [PencilCritical](Levi/PencilCritical.lean) — Critical fibers of the affine pencil

Direct project dependencies: [PencilDiskLimit](Levi/PencilDiskLimit.lean), [PencilContactLocus](Levi/PencilContactLocus.lean), [PencilTransport](Levi/PencilTransport.lean)

`affine_hol` · `affinePoint_continuous` · `AtCenter.circles` · `off_limit` (private) · `has_limit`

## [PencilCriticalAssembly](Levi/PencilCriticalAssembly.lean) — Degeneration of the solved pencil

Direct project dependencies: [PencilMorse](Levi/PencilMorse.lean), [PencilSpatialCharts](Levi/PencilSpatialCharts.lean), [PencilSurvivor](Levi/PencilSurvivor.lean)

`compact_thin_bad` · `closed_bad` · `degeneration`

## [PencilCriticalHeight](Levi/PencilCriticalHeight.lean) — Critical values of harmonic heights

Direct project dependencies: [PencilLaplacian](Levi/PencilLaplacian.lean)

`dz_zero_iff` (private) · `harmonic_dz_analytic` (private) · `critical_local` (private) · `countable_critical_height`

## [PencilCurveExtension](Levi/PencilCurveExtension.lean) — Holomorphic extension of a real analytic complex-valued curve

`real_curve_extension`

## [PencilCuts](Levi/PencilCuts.lean) — A cut described without moving roots

Direct project dependencies: [PencilRawPiece](Levi/PencilRawPiece.lean), [PencilAssembly](Levi/PencilAssembly.lean)

`changes` · `injective` · `degree`

## [PencilDefining](Levi/PencilDefining.lean) — Real analytic defining functions in projective coordinates

Direct project dependencies: [Smooth](Levi/Smooth.lean)

## [PencilDensity](Levi/PencilDensity.lean) — Cone angle and completeness for the constructed fiber solution

Direct project dependencies: [PencilReference](Levi/PencilReference.lean), [PencilAngle](Levi/PencilAngle.lean)

`angle` · `asymptotic` · `complete`

## [PencilDirichlet](Levi/PencilDirichlet.lean) — Removing the shift in the linear Dirichlet input

Direct project dependencies: [PencilCompact](Levi/PencilCompact.lean)

`uniform_limit` (private) · `limit_solves` (private) · `increase` · `of_zero` · `shifted` · `ConeCollar.solve_of_poisson`

## [PencilDiscriminant](Levi/PencilDiscriminant.lean) — Finiteness of the branch parameters of the affine pencil

Direct project dependencies: [PencilCount](Levi/PencilCount.lean)

`specialize` (private) · `poly_degree` (private) · `poly_zero` (private) · `coeff_comb` (private) · `comb_eq` (private) · `common_root` (private) · `nonsingular` (private) · `tilt_map` (private) · `euler` (private) · `tilt_bound` (private) · `tilt_degree` (private) · `tilt_eval` (private) · `bivariate` (private) · `finite_chart` (private) · `switch_multiple` (private) · `AtCenter.finite_multiple`

## [PencilDiskLimit](Levi/PencilDiskLimit.lean) — From local first jets to convergence of the actual sum on a disk

Direct project dependencies: [PencilWindows](Levi/PencilWindows.lean)

`disk_enumerate` · `disk_limit`

## [PencilDistance](Levi/PencilDistance.lean) — Intrinsic distance to the boundary in Section 2

Direct project dependencies: [PencilDensity](Levi/PencilDensity.lean)

`strict` (private) · `secant` (private) · `projection` (private) · `distance_ratio` · `distance_limit` · `distance`

## [PencilDivisor](Levi/PencilDivisor.lean) — A canonical sum in the affine pencil frame

Direct project dependencies: [PencilProjective](Levi/PencilProjective.lean), [PencilGeometry](Levi/PencilGeometry.lean)

`NormalizedCenter.atCenter` · `affine_diff` · `affine_contact` · `AtCenter.nonzero` · `AtCenter.card_bound` · `AtCenter.sum_eq` · `positive_of_holomorphic_difference`

## [PencilEnergy](Levi/PencilEnergy.lean) — The positive variation identity for all complementary domains

Direct project dependencies: [PencilGreen](Levi/PencilGreen.lean), [PencilStokes](Levi/PencilStokes.lean)

`energy_nonneg` · `contDiff` · `derivative` · `equation_9` · `positive`

## [PencilExceptional](Levi/PencilExceptional.lean) — The exceptional residue from bounded vertical derivatives

Direct project dependencies: [PencilParametric](Levi/PencilParametric.lean)

`centerLog_eq` · `OrdinaryEstimates.affine_diff` · `good_inverse` · `target_diff` (private) · `switch_diff` (private) · `finite_change` (private) · `center_change` (private) · `scaled_bound` (private) · `scaled_frame` (private) · `ordinary` (private) · `central` (private) · `separate` (private) · `residue` · `no_estimates_of_bounds`

## [PencilExceptionalBounds](Levi/PencilExceptionalBounds.lean) — A punctured family estimate at an isolated limiting zero

Direct project dependencies: [PencilExceptional](Levi/PencilExceptional.lean), [PencilInterior](Levi/PencilInterior.lean), [PencilSideBounds](Levi/PencilSideBounds.lean)

`away` (private) · `uniform_circle` (private) · `upper` (private) · `gradient` · `norm_fiberU` (private) · `transfer` · `GenericCenter.distinguished_meets`

## [PencilExceptionalMetric](Levi/PencilExceptionalMetric.lean) — A bounded fiber coordinate near the exceptional parameter

Direct project dependencies: [PencilExceptionalBounds](Levi/PencilExceptionalBounds.lean)

`direction_cont` (private) · `lift_cont` (private) · `kernel_cont` · `loc_cont` · `lift_inverse` · `loc_inverse` · `direction_switch` (private) · `lift_switch` · `loc_switch` · `kernel_switch` · `isolated` · `regular` · `uniform_bound` · `lower` (private) · `differential_bound` · `finite_change` · `center_change` · `choose_side` (private) · `log_smooth` (private) · `center_bound` · `finite_bound` · `no_estimates_of_sides`

## [PencilExistence](Levi/PencilExistence.lean) — Existence of the reduced logarithm in Section 2

Direct project dependencies: [PencilHarmonicDisk](Levi/PencilHarmonicDisk.lean), [PencilPerron](Levi/PencilPerron.lean)

`PlanarPoisson.HasBarriers.dirichlet` · `ConeCollar.solve_unconditional`

## [PencilExtension](Levi/PencilExtension.lean) — Extension of the smooth Levi direction for the pencil argument

Direct project dependencies: [HolomorphicCollar](Levi/HolomorphicCollar.lean), [RationalSlope](Levi/RationalSlope.lean), [ManuscriptFlow](Levi/ManuscriptFlow.lean)

`SmoothLeviFlat.pencil_extension`

## [PencilFiber](Levi/PencilFiber.lean) — From a family of regularized log densities to the variation formula

Direct project dependencies: [PencilEnergy](Levi/PencilEnergy.lean), [PencilLaplacian](Levi/PencilLaplacian.lean)

`Interior.equation` · `source_eq` (private) · `density_sq` · `of_C2` · `pw` (private) · `qw` (private) · `uw` (private) · `ww` (private) · `deriv_axis` (private) · `curl_analytic` (private) · `sw` (private) · `equation_6` · `simple` · `smooth_coeff` · `eqn` · `pde` (private)

## [PencilFinal](Levi/PencilFinal.lean) — The cone metric obstruction for a foliated real hypersurface

Direct project dependencies: [PencilOrdinaryLimits](Levi/PencilOrdinaryLimits.lean), [PencilExceptionalMetric](Levi/PencilExceptionalMetric.lean), [PencilSurvivorDistinguished](Levi/PencilSurvivorDistinguished.lean), [PencilConstruction](Levi/PencilConstruction.lean)

`GenericCenter.ordinary_base` · `cone_metric_nonexistence`

## [PencilFlux](Levi/PencilFlux.lean) — Stokes' formula on the regular squares of the pencil base

`flux_eq_integral` · `flux_nonneg` · `re_vertical` (private) · `im_horizontal` (private) · `edge_sum` (private) · `opposite_grid` (private) · `flux_grid` · `opposite_bound` (private) · `flux_lower`

## [PencilGeneric](Levi/PencilGeneric.lean) — Choosing a pencil away from specified incidence loci

Direct project dependencies: [PencilCount](Levi/PencilCount.lean), [Smooth](Levi/Smooth.lean), [Isolated](Levi/Isolated.lean), [ProjectiveTools](Levi/ProjectiveTools.lean)

`polar_nonzero` · `avoid_equations` · `avoid_lines` · `avoid_polars` · `normalized_center_in_open` · `normalized_center_avoiding` · `equation_through_pair` · `gauss_deriv_apply` · `gauss_deriv_hom` · `gauss_deriv_radial` · `radial_jet` · `gauss_injective_of_simple` · `gauss_open_of_simple` · `gauss_critical_null` · `simple_of_gauss_injective` · `GaussRegular.injective` · `same_gauss_lift` · `GaussRegular.injective_at_contact` · `GaussRegular.simple_contact` · `NormalizedCenter.frame` · `center_avoiding_values` · `singular_lift` (private) · `generic_center_avoiding` · `generic_center` · `generic_center_transverse_of_null` · `centered_finite_coefficient` · `GenericCenter.finite_direction` · `GenericCenter.finite_simple` · `GenericCenter.count` · `patchCone_diff` (private) · `patchCone_null` (private) · `patchCone_covers` (private) · `smooth_cone_null` · `generic_center_transverse` · `GenericCenter.avoids_finite` · `smooth_generic_center` · `tangent_generic_center`

## [PencilGeometry](Levi/PencilGeometry.lean) — Tangency divisors on projective lines

Direct project dependencies: [PencilResidue](Levi/PencilResidue.lean), [NoEquation](Levi/NoEquation.lean), [Darboux](Levi/Darboux.lean), [ProjectiveClosure](Levi/ProjectiveClosure.lean)

`pairing_diff` · `pairing_hom` · `contact_diff` · `contact_growth` · `polynomial_of_growth` (private) · `contact_polynomial` · `lineFrame_exists` · `LineFrame.span` · `pairing_add` · `pairing_smul` · `contact_transition` · `contact_zero_swap` (private) · `LineFrame.invariant` · `LineFrame.contact_roots` · `LineFrame.finite_contacts` · `no_invariant_line` · `firstJet_continuous` · `firstJet_direction` · `contact_deriv` · `invariant_of_inflections` · `lineFrame_at` · `tangentLine_apply` · `regular_frame` · `noninflection_near` · `centeredMap_apply` · `normalize_center` · `normalized_center_near` · `normalized_center_off`

## [PencilGreen](Levi/PencilGreen.lean) — Green's identity for the punctured fibers of a pencil

Direct project dependencies: [PencilVariation](Levi/PencilVariation.lean)

`slice_zero` (private) · `int_dx` · `int_dy` · `SliceRegular.integrable_bar` · `SliceRegular.integral_bar` · `kernel_inner` (private) · `kernel_ae` (private) · `principalPart_bar` · `disk_integrable` (private) · `disk_integral` (private) · `bar_correctedFlux` (private) · `green` · `density_nonneg` · `diff` · `eq` · `integrable` · `energy_identity` · `identity` · `nonneg` · `integrableOn_inv_dist` · `SliceBounds.integrable_dir` · `goodSlice_of_line` (private) · `SliceRegular.of_bounds` · `circle_limit` · `PuncturedGreen.inner_limit`

## [PencilGrid](Levi/PencilGrid.lean) — Counting the squares that meet a critical value

Direct project dependencies: [PencilFlux](Levi/PencilFlux.lean)

`nearRows_card` (private) · `cover_grid` · `inSquare.dist_le` · `inSquare.grid` · `compact_square`

## [PencilHarmonicDisk](Levi/PencilHarmonicDisk.lean) — Harmonic Dirichlet problem on a disk

Direct project dependencies: [PencilHarmonicLimit](Levi/PencilHarmonicLimit.lean)

`product_re` (private) · `mixed` (private) · `mul_modes_ordered` (private) · `mul_modes` (private) · `Modes.mul` (private) · `const_mode` (private) · `separates` (private) · `Modes.entire` (private) · `approximate` · `harmonic_disk`

## [PencilHarmonicLimit](Levi/PencilHarmonicLimit.lean) — Extending uniform boundary approximations to the closed disk

Direct project dependencies: [PencilInterior](Levi/PencilInterior.lean), [PencilPoisson](Levi/PencilPoisson.lean)

`harmonic_disk_dist_le` · `harmonic_disk_limit`

## [PencilHeight](Levi/PencilHeight.lean) — Choosing two compact interfaces

Direct project dependencies: [PencilTwoRegions](Levi/PencilTwoRegions.lean), [PencilDistance](Levi/PencilDistance.lean)

`extend_height` (private) · `StraightBoundary.regions`

## [PencilIncidence](Levi/PencilIncidence.lean) — Null incidence families for center selection

Direct project dependencies: [PencilGeneric](Levi/PencilGeneric.lean)

`project_shift` (private) · `param_diff` (private) · `param_null` (private) · `param_covers` (private) · `conormal_lines_null` · `countable_conormal_lines_null` · `exists_generic_off_null` · `exists_generic_off_curves`

## [PencilInfinity](Levi/PencilInfinity.lean) — The sign at the exceptional direction

Direct project dependencies: [PencilFlux](Levi/PencilFlux.lean)

`inverse_chart_limit` · `inward` (private) · `compare_sides` (private) · `flux_negative`

## [PencilInflection](Levi/PencilInflection.lean) — Countably many arcs covering the real inflection locus

Direct project dependencies: [PencilBranches](Levi/PencilBranches.lean)

`plaqueJet_succ` · `plaqueJet_analytic` · `plaqueJet_exists` · `plaqueJet_simple` · `countable_witness` (private) · `countable_simple_graphs` (private) · `countable_zero_graphs` · `real_germ_arc` (private) · `countable_real_arcs` · `countable_zero_curves`

## [PencilInterior](Levi/PencilInterior.lean) — Uniform interior bounds at a singular parameter

Direct project dependencies: [PencilCompact](Levi/PencilCompact.lean), [PencilSurvival](Levi/PencilSurvival.lean)

`denominator_second` (private) · `denominator_lap` (private) · `gap_pos` (private) · `diskUpper_smooth` (private) · `disk_upper_compare` · `maximum_from_circle` · `compact_upper` (private) · `norm_lower` (private) · `upper_near` (private) · `away` · `local_upper` · `uniform_upper` · `interiorBounds` · `local_lower_of_bounded` · `precompact`

## [PencilIntrinsic](Levi/PencilIntrinsic.lean) — Variation at fixed transverse coordinate

Direct project dependencies: [PencilVariation](Levi/PencilVariation.lean)

`dz_log_norm` · `dz_graph` · `intrinsic_ring` (private) · `variation_intrinsic` · `integral_closed`

## [PencilIteration](Levi/PencilIteration.lean) — Monotone iteration for the Dirichlet truncations in Section 2

Direct project dependencies: [PencilParameter](Levi/PencilParameter.lean), [Dirichlet](Levi/Dirichlet.lean)

`shift_exists` · `regular_source` · `regular_step` · `boundary_step` · `equation_step` · `compare` (private) · `lo_step` · `hi_step` · `step_mono` · `bounds` · `monotone` · `uniform_bound` · `tendsto_sup` · `step_trace` (private) · `trace_of_limit` · `converges` · `cone_truncation_exists` · `lap_scaled` (private) · `core_bound` · `estimate` · `ReducedSolution.unique` · `cone_exhaustion_exists` · `open_truncate` · `closure_truncate` · `solve`

## [PencilLaplacian](Levi/PencilLaplacian.lean) — Relating the real and complex cone equations

Direct project dependencies: [PencilMixed](Levi/PencilMixed.lean), [DiskCurvature](Levi/DiskCurvature.lean)

`dbar_dz_real` · `equation_3` · `log_density_lap`

## [PencilLeafMotion](Levi/PencilLeafMotion.lean) — Holomorphic continuation on a collar of a transverse member

Direct project dependencies: [PencilOmittedFamily](Levi/PencilOmittedFamily.lean), [PencilIntrinsic](Levi/PencilIntrinsic.lean)

`originalLift_eq` (private) · `lift_nonzero` (private) · `originalLift_hol` (private) · `originalLift_pairing` (private) · `RealBoxes.omitted_integral` · `vertical` · `nearby` · `inverse_chart_of_vertical` · `inverse_chart` · `local_motion`

## [PencilMatching](Levi/PencilMatching.lean) — Matching the two quotient estimates across the overlap

Direct project dependencies: [PencilHeight](Levi/PencilHeight.lean), [PencilLeafMotion](Levi/PencilLeafMotion.lean)

`compact_allowance` · `CollarMotion.transport` · `abs_le_abs_sub_add_abs` (private) · `level_compact` (private) · `match_upper` · `match_lower`

## [PencilMixed](Levi/PencilMixed.lean) — One parameter derivative suffices for the variation of a cone metric

Direct project dependencies: [PencilVariation](Levi/PencilVariation.lean)

`quot_points` (private) · `quotient_gradient` (private) · `interchange` (private) · `fixed_apply` (private) · `wir_neg` (private) · `diff_pair` (private) · `base_pair` (private) · `fiber_pair` (private) · `wir_commute` (private) · `baseU_diff_one` · `mixed_U_one` · `source_U_one` · `MixedRegular.of_contDiffAt` · `mixedRegular_ofReal` (private) · `baseU_diff` · `mixed_U` · `source_U`

## [PencilMorse](Levi/PencilMorse.lean) — A metric contact chart constructed at a quadratic tangency

Direct project dependencies: [PencilMorseMap](Levi/PencilMorseMap.lean), [PencilMorsePiece](Levi/PencilMorsePiece.lean)

`frame` · `slice` · `ordinary_height` · `V_cont` · `patch` · `lower` · `pieces` · `overlap` · `boundary_contact`

## [PencilMorseFrame](Levi/PencilMorseFrame.lean) — Affine first integrals at real tangencies

Direct project dependencies: [PencilParametric](Levi/PencilParametric.lean)

`affine_firstIntegral` (private) · `RealBoxes.contact_integral` · `centered` · `chart` · `RealBoxes.morse_chart`

## [PencilMorseMap](Levi/PencilMorseMap.lean) — Inverse coordinates and the exact frame at a real contact

Direct project dependencies: [PencilMorseFrame](Levi/PencilMorseFrame.lean)

`q_zero` · `W_zero` · `X_zero` · `Y_zero` · `Z_zero` · `q_hol` · `W_hol` · `X_hol` · `Y_hol` · `Z_hol` · `g_hol` · `g_ne` · `Y_lim` · `Z_lim` · `Z_eq` · `Y_eq` · `right` · `left` · `W_ne` · `eq_V` · `real`

## [PencilMorsePiece](Levi/PencilMorsePiece.lean) — The curvature equation and trace in inverse fiber coordinates

Direct project dependencies: [PencilSideBounds](Levi/PencilSideBounds.lean)

`off_real` · `interior` · `trace` · `boundary_piece_of_frame`

## [PencilMotionDensity](Levi/PencilMotionDensity.lean) — Constant curvature and common boundary trace in the transported coordinate

Direct project dependencies: [PencilMotionGlue](Levi/PencilMotionGlue.lean), [PencilSideBounds](Levi/PencilSideBounds.lean)

`fiber_hol` · `fiber_deriv` · `initial_vertical` · `initial_density` · `motion_curvature` · `affine_chart` (private) · `local_straight` · `motion_trace`

## [PencilMotionError](Levi/PencilMotionError.lean) — Chain rule for moving difference quotients

Direct project dependencies: [PencilMotionVariation](Levi/PencilMotionVariation.lean), [PencilParameter](Levi/PencilParameter.lean)

`segment_eventually` (private) · `along_segment` (private) · `quotient_error`

## [PencilMotionGlue](Levi/PencilMotionGlue.lean) — Gluing the holomorphic leaf motion on a compact collar

Direct project dependencies: [PencilLeafMotion](Levi/PencilLeafMotion.lean)

`constant` · `unique` · `congr` · `motion_radius` (private) · `collar_motion` · `RealBoxes.leaf_motion`

## [PencilMotionVariation](Levi/PencilMotionVariation.lean) — First variation in the transported collar

Direct project dependencies: [PencilMotionDensity](Levi/PencilMotionDensity.lean)

`dz_add` · `factor_initial` · `factor_ne` · `factor_hol` · `correction_smooth` · `horizontal_deriv` · `horizontal_eq` (private) · `horizontal_diff` (private) · `alongP` (private) · `factor_deriv` · `variation`

## [PencilNormalForm](Levi/PencilNormalForm.lean) — The fold at a real contact of the pencil

Direct project dependencies: [PencilArcs](Levi/PencilArcs.lean), [PencilResidue](Levi/PencilResidue.lean)

`slot_norm` (private) · `slot_apply` (private) · `slot_diff` (private) · `divided_apply` (private) · `divided_pos` (private) · `divide` · `divide_graph` · `analyticW` · `alongFirst` (private) · `vertical_product` (private) · `equationW` (private) · `square_factor` · `unit_root` (private) · `fiber_chart` (private) · `normal_form` · `q_zero` · `target` · `inverse_zero` · `equation_14` · `uniform_patch` · `base_inverse` · `projected_arc` · `thin_critical` · `RealContactAt.cover` · `compact_contact_arcs` · `thin_contacts`

## [PencilObstruction](Levi/PencilObstruction.lean) — The pencil obstruction

Direct project dependencies: [PencilEnergy](Levi/PencilEnergy.lean), [PencilResidue](Levi/PencilResidue.lean)

`extend_coefficient` · `pencil_obstruction` · `pencil_obstruction_of_arcs`

## [PencilOmission](Levi/PencilOmission.lean) — Bounded charts on a cut projective line

Direct project dependencies: [PencilChoice](Levi/PencilChoice.lean)

`OmittedCharts.boundary` · `omittedLift_eq` · `omittedPoint_eq`

## [PencilOmittedFamily](Levi/PencilOmittedFamily.lean) — The foliation and the metric in a bounded chart

Direct project dependencies: [PencilSolved](Levi/PencilSolved.lean), [PencilContinueEquation](Levi/PencilContinueEquation.lean)

`lift_hol` (private) · `omittedFamily_holP` · `omittedFamily_holQ` · `AtCenter.omittedP_zero_ne` · `omittedP_eq` · `omittedP_zero_iff` · `omitted_deriv` (private) · `AtCenter.omitted_simple` · `omittedW_diff` (private) · `omitted_coeff` (private) · `omitted_switch` · `SolvedPencil.unflip_diff`

## [PencilOrdinaryBoundary](Levi/PencilOrdinaryBoundary.lean) — Straightening an ordinary boundary point

Direct project dependencies: [PencilChoice](Levi/PencilChoice.lean)

`RealBoxes.firstIntegral` · `RealBoxes.boundary_germ` · `RealBoxes.affine_straightening` · `RealBoxes.affine_boundary`

## [PencilOrdinaryLimits](Levi/PencilOrdinaryLimits.lean) — Parameter differentiation on an ordinary member of the pencil

Direct project dependencies: [PencilMatching](Levi/PencilMatching.lean), [PencilCommonTrace](Levi/PencilCommonTrace.lean), [PencilOrdinarySetup](Levi/PencilOrdinarySetup.lean), [PencilMotionError](Levi/PencilMotionError.lean), [PencilCollarPair](Levi/PencilCollarPair.lean), [PencilSpatialVariation](Levi/PencilSpatialVariation.lean), [PencilSecantFiber](Levi/PencilSecantFiber.lean)

`matching` (private) · `comparison` · `collar_estimate` · `controlled` · `local_bound` (private) · `moving` · `ordinary_estimates`

## [PencilOrdinarySetup](Levi/PencilOrdinarySetup.lean) — Fixed ordinary domains with moving collars

Direct project dependencies: [PencilCriticalAssembly](Levi/PencilCriticalAssembly.lean), [PencilMotionGlue](Levi/PencilMotionGlue.lean)

`other_intersection` (private) · `GenericCenter.ordinary_domain`

## [PencilParameter](Levi/PencilParameter.lean) — Parameter dependence on a chamber of transverse fibers

Direct project dependencies: [PencilComparison](Levi/PencilComparison.lean), [PencilMixed](Levi/PencilMixed.lean)

`linear_compare` · `Linearized.le` · `Linearized.unique` · `linear_barrier` · `quadratic_bound` · `joint` · `line` · `continuous_line` · `line_bound` · `increment` (private) · `frechet` · `continuous_parameter` · `liouvilleSecant_nonneg` · `liouvilleSecant_mul` · `difference_equation` · `QuotientControl.linearized` · `parameter_C1` · `joint` · `continuous_along` · `increment` (private) · `frechet` · `joint_C1` · `Estimates.C1` · `split_real` (private) · `mixed_regular`

## [PencilParametric](Levi/PencilParametric.lean) — Regular charts for the metrics actually constructed on the two sides

Direct project dependencies: [PencilConstruction](Levi/PencilConstruction.lean), [PencilOmittedFamily](Levi/PencilOmittedFamily.lean), [PencilContinueEquation](Levi/PencilContinueEquation.lean), [PencilDistance](Levi/PencilDistance.lean), [PencilSliceBoundary](Levi/PencilSliceBoundary.lean)

`local_value` · `unflip` · `interior` · `change`

## [PencilPerron](Levi/PencilPerron.lean) — The Perron method on bounded planar domains

Direct project dependencies: [PencilBarriers](Levi/PencilBarriers.lean)

`of_smooth` · `Subharmonic.compare` · `inherits` (private) · `Competitor.maximum` · `Competitor.replace` · `lap_const` (private) · `regular_const` (private) · `below` · `above` · `le_envelope` · `envelope_le` · `dominate` (private) · `harmonic` · `boundary` · `continuous` · `perron`

## [PencilPlaque](Levi/PencilPlaque.lean) — Inflections of a projective plaque

Direct project dependencies: [PencilGeneric](Levi/PencilGeneric.lean)

`firstJet_hom` · `plaqueInflection_zero` · `plaqueInflection_analytic` · `jet_proportional` (private) · `pairing_deriv` (private) · `tangent_persists` (private) · `projective_nonconstant` (private) · `finite_tangencies` (private) · `plaqueInflection_nonzero`

## [PencilPoisson](Levi/PencilPoisson.lean) — Reduction to the harmonic Dirichlet problem on the planar truncations

Direct project dependencies: [PencilDirichlet](Levi/PencilDirichlet.lean)

`apply_linear` (private) · `lap_exp` (private) · `lap_sum` (private) · `ExpSum.mul` (private) · `ExpSum.primitive` (private) · `separates` (private) · `approximate` · `approximate_on_domain` (private) · `joint` (private) · `limit_solution` · `converge` · `HarmonicDirichlet.poisson` · `ConeCollar.solve_of_harmonic`

## [PencilPole](Levi/PencilPole.lean) — Local control after subtracting the singular part

Direct project dependencies: [PencilGreen](Levi/PencilGreen.lean)

`vanishing_numerator_bound` · `principalPart_bound` · `flux_pole_bound`

## [PencilProjective](Levi/PencilProjective.lean) — The projective input to the pencil obstruction

Direct project dependencies: [PencilObstruction](Levi/PencilObstruction.lean), [PencilFiber](Levi/PencilFiber.lean), [NoEquation](Levi/NoEquation.lean)

`invertForm_change` · `CenterData.equation_13` · `RegularFiber.equation_9` · `cubic_residue` · `projective_obstruction`

## [PencilPullback](Levi/PencilPullback.lean) — Pullback of the solved equation from a bounded chart

Direct project dependencies: [PencilOmission](Levi/PencilOmission.lean), [PencilReference](Levi/PencilReference.lean)

`omittedP_hol` · `flipCoord_hol` · `flipCoord_deriv` · `flipCoord_ne` · `omitted_transition` · `omittedPoint_inverse` · `omittedP_ne` · `pull_equation`

## [PencilQuotients](Levi/PencilQuotients.lean) — Compactness for the parameter quotients in Section 3

Direct project dependencies: [PencilCompact](Levi/PencilCompact.lean)

`regular_quot` (private) · `bounded` (private) · `compact` · `toInteriorQuotient` · `compact` · `pointed` (private) · `values` (private) · `control` · `jets` · `fiber` · `first` · `scalar` · `mixed_regular`

## [PencilRawPiece](Levi/PencilRawPiece.lean) — Enumeration of the moving roots on a bounded piece

Direct project dependencies: [PencilBranches](Levi/PencilBranches.lean), [PencilCollarFlux](Levi/PencilCollarFlux.lean)

`hol_closure` · `mem_zeros` · `germ` (private) · `finite` · `n_eq` · `hol` · `at_base` · `inside` · `roots` · `zero` · `local_unique` · `exhaustive` · `distinct` · `along` · `eventually_simple` · `eventually_exhaustive` · `nearby`

## [PencilRealBoxes](Levi/PencilRealBoxes.lean) — Local real plaques in the original projective coordinates

Direct project dependencies: [PencilIncidence](Levi/PencilIncidence.lean), [PencilInflection](Levi/PencilInflection.lean), [PencilAssembly](Levi/PencilAssembly.lean), [ManuscriptFlow](Levi/ManuscriptFlow.lean)

`leaf_deriv` · `leaf_analytic` · `frame` · `frames` · `GenericCenter.contact_frame`

## [PencilRealCharts](Levi/PencilRealCharts.lean) — From lifted plaque charts to real straightening

Direct project dependencies: [PencilRecenter](Levi/PencilRecenter.lean)

`coneChart_analytic` (private) · `coneChart_deriv` (private) · `coneChart_inj` (private) · `plaque_integral_rel` (private) · `plaque_first_integral` · `plaque_first_integral_iff` · `NormalizedCenter.realStraightening`

## [PencilRecenter](Levi/PencilRecenter.lean) — Transporting the real contact set into the pencil chart

Direct project dependencies: [PencilContactLocus](Levi/PencilContactLocus.lean), [PencilGeneric](Levi/PencilGeneric.lean)

`projectiveAction_point` · `continuous_projectiveAction` · `NormalizedCenter.mem_recenter` · `NormalizedCenter.compact_recenter` · `GenericCenter.geometry` · `centered_affine_jet` · `NormalizedCenter.simple_of_jet`

## [PencilReference](Levi/PencilReference.lean) — Gluing the analytic arclength charts

Direct project dependencies: [PencilStraightening](Levi/PencilStraightening.lean), [PencilArcLength](Levi/PencilArcLength.lean)

`StraightBoundary.accumulates` · `nearby` · `ratio_real` (private) · `tangent` (private) · `translate` (private) · `transition` · `arcData_neg` (private) · `arcData_add` (private) · `arcData_agree` (private) · `glue` (private) · `StraightBoundary.collar_of_arclength` · `strict` (private) · `secant` (private) · `projection` (private) · `StraightBoundary.height_ratio` · `StraightBoundary.profile_diff` · `FiberSolution.unique` · `StraightBoundary.solve_of_arclength` · `StraightBoundary.arclength` · `StraightBoundary.solve` · `StraightBoundary.solve_all`

## [PencilRegular](Levi/PencilRegular.lean) — Gluing the energy identity in bounded charts

Direct project dependencies: [PencilDivisor](Levi/PencilDivisor.lean), [PencilSlices](Levi/PencilSlices.lean), [PencilTransition](Levi/PencilTransition.lean)

`eventually_injective_at` · `holomorphic` · `separate` · `compare` · `variation` · `positive`

## [PencilRegularTangency](Levi/PencilRegularTangency.lean) — Invariance tested only on the regular locus

Direct project dependencies: [PencilRealBoxes](Levi/PencilRealBoxes.lean)

`RegularTangency.tangent`

## [PencilResidue](Levi/PencilResidue.lean) — The exceptional direction of the pencil

`coeff_fiber` · `coeff_base` · `coeff_frame` · `coeff_base_frame` · `pencil_log_deriv` · `blowDown_zero` · `blowDown_analytic` · `vertical_analytic` · `blowDown_fderiv` · `vertical_fderiv` · `horizontal_fderiv` · `curl_blowDown` · `vertical_fderiv_zero` · `simple_branch` · `exceptional_branch` · `pencilTerm_split` · `pole_expansion` (private) · `expansion` · `residue` · `metricDerivative_frame` · `frameCoeff_unit` · `homogeneous_transition` · `homogeneous_pencilTerm`

## [PencilSaturatedTangency](Levi/PencilSaturatedTangency.lean) — From saturated real hypersurfaces to regular tangency

Direct project dependencies: [PencilRegularTangency](Levi/PencilRegularTangency.lean), [PencilDefining](Levi/PencilDefining.lean), [PencilAnalyticSmooth](Levi/PencilAnalyticSmooth.lean)

`AnalyticHypersurface.no_interior` · `saturated_regular_tangency` · `AnalyticHypersurface.regularTangency` · `AnalyticLeviFlat.no_interior` · `saturated_tangency`

## [PencilSecant](Levi/PencilSecant.lean) — Secant equations for the moving-parameter quotients

Direct project dependencies: [PencilIteration](Levi/PencilIteration.lean)

`secant_eq` (private) · `secant_collar` · `secant_repr` (private) · `tendsto_liouvilleSecant` · `left_lim` (private) · `right_lim` (private) · `coeff_lim` (private) · `source_lim` (private) · `near` (private) · `secant_core` · `secant_residual`

## [PencilSecantFiber](Levi/PencilSecantFiber.lean) — Interior secant equations in an omitted-point chart

Direct project dependencies: [PencilSecant](Levi/PencilSecant.lean), [PencilQuotients](Levi/PencilQuotients.lean), [PencilSpatial](Levi/PencilSpatial.lean)

`weight_smooth` (private) · `weight_regular` (private) · `secant_estimate` · `interior_quotient`

## [PencilSelection](Levi/PencilSelection.lean) — A single center satisfying the real and complex conditions

Direct project dependencies: [PencilRealBoxes](Levi/PencilRealBoxes.lean), [PencilPlaque](Levi/PencilPlaque.lean)

`RealBox.null` · `select_center`

## [PencilSideBounds](Levi/PencilSideBounds.lean) — Boundary traces in arbitrary frames and the uniform lower estimate

Direct project dependencies: [PencilOmittedFamily](Levi/PencilOmittedFamily.lean), [PencilSides](Levi/PencilSides.lean)

`profile_change` (private) · `active_eventually` (private) · `affine_trace` · `local_trace` · `H_blowup` (private) · `affine_blowup` · `local_blowup` · `smooth`

## [PencilSideBoundsExtra](Levi/PencilSideBoundsExtra.lean) — Uniform lower bounds near arbitrary affine pencil parameters

Direct project dependencies: [PencilSideBounds](Levi/PencilSideBounds.lean), [PencilSpatial](Levi/PencilSpatial.lean), [PencilComparison](Levi/PencilComparison.lean)

`PencilSides.uniform_bound` · `side_lower` · `side_lower_at` · `affine_side_lower` (private) · `affine_lower` · `affine_local_lower`

## [PencilSides](Levi/PencilSides.lean) — Bounded fiber charts from separation and transversality

Direct project dependencies: [PencilOmission](Levi/PencilOmission.lean)

`disjoint_other` · `cover_other` · `affine_nhds` (private) · `straighten` (private) · `accumulates` · `omitted_cont` (private) · `omitted_inv` (private) · `bounded` · `frontier_eq` · `charts` · `GenericCenter.affine_meets` · `projective_inverse` (private)

## [PencilSliceBoundary](Levi/PencilSliceBoundary.lean) — Slicing a straightened real boundary

Direct project dependencies: [PencilReference](Levi/PencilReference.lean), [PencilSlices](Levi/PencilSlices.lean)

`StraightBoundary.local_arc` · `StraightBoundary.sliced`

## [PencilSlices](Levi/PencilSlices.lean) — From the boundary estimates to the Green formula

Direct project dependencies: [PencilFiber](Levi/PencilFiber.lean), [PencilPole](Levi/PencilPole.lean)

`Sliced.null` · `Sliced.union` · `square_level` (private) · `Sliced.circle` · `sliced` · `weight_ge` · `Near.bounded` · `Near.add` · `Near.sum` · `smooth_bound` (private) · `Near.smooth` · `kernel_in` (private) · `kernel_out` (private) · `Near.kernel` · `kernel_continuous` · `global` · `corrected_eq` · `smoothP` (private) · `smoothQ` (private) · `smoothCurl` (private) · `numerator_C1` (private) · `ratio` (private) · `interior_C1` (private) · `ext_inside` (private) · `ext_outside` (private) · `ext_continuous` (private) · `ext_diff` (private) · `ext_near` (private) · `simple_numerator` · `near_pole` (private) · `near_all` (private) · `bounds` · `finite_fiber` (private) · `arc` · `of_arcs` · `bar_le_deriv` (private) · `flux_deriv_le` (private) · `Collar.flux_bounds`

## [PencilSolved](Levi/PencilSolved.lean) — The reduced logarithm on the ordinary fibers

Direct project dependencies: [PencilPullback](Levi/PencilPullback.lean), [PencilOrdinaryBoundary](Levi/PencilOrdinaryBoundary.lean), [PencilReference](Levi/PencilReference.lean), [PencilCuts](Levi/PencilCuts.lean)

`OmittedCharts.straight` · `unique` · `germ` · `equation` · `curvature`

## [PencilSpatial](Levi/PencilSpatial.lean) — Joint continuity of the spatial derivative

Direct project dependencies: [PencilChamber](Levi/PencilChamber.lean), [PencilParametric](Levi/PencilParametric.lean)

`rectangle` · `Graph.continuous` · `omittedPoint_joint` · `regular_chart` · `continuous_spatial` · `local_C1_of_moving`

## [PencilSpatialCharts](Levi/PencilSpatialCharts.lean) — Scalar limits in fixed omitted-point coordinates

Direct project dependencies: [PencilSpatialRegular](Levi/PencilSpatialRegular.lean)

`local_change_fixed` · `local_limits` · `local_C1` · `affine_C1`

## [PencilSpatialJets](Levi/PencilSpatialJets.lean) — Differentiating a family of elliptic equations in the parameter

Direct project dependencies: [PencilSpatial](Levi/PencilSpatial.lean)

`joint` · `line` · `continuous_along` · `increment` (private) · `frechet` · `joint_C1` · `lap_scaled` (private) · `quot_converges` (private) · `quot_joint` (private) · `regular_quot` (private) · `jets` (private) · `smooth_base` · `quot` · `swap` (private) · `smooth_spatial` · `lap_spatial` · `spatial_eq` · `continuous_directional` · `differentiated` · `directional_C1`

## [PencilSpatialRegular](Levi/PencilSpatialRegular.lean) — Interior regularity of the reduced metric

Direct project dependencies: [PencilSpatialJets](Levi/PencilSpatialJets.lean)

`insert_spatial` (private) · `of_smooth` · `const` · `congr` · `add` · `mul` · `exp` · `of_transfer` · `jet` · `first_source` · `directional_source` · `mixed` · `base_regular` · `gradient_regular` · `regularity`

## [PencilSpatialVariation](Levi/PencilSpatialVariation.lean) — The ordinary estimates from scalar limits and collar quotients

Direct project dependencies: [PencilSpatialCharts](Levi/PencilSpatialCharts.lean), [PencilMotionVariation](Levi/PencilMotionVariation.lean), [PencilHeight](Levi/PencilHeight.lean)

`logDensity_base` · `deriv_bound` (private) · `variation_order` · `ordinary_of_limits`

## [PencilStokes](Levi/PencilStokes.lean) — Stokes across a finite family of critical curves

Direct project dependencies: [PencilArcs](Levi/PencilArcs.lean), [PencilGrid](Levi/PencilGrid.lean), [PencilInfinity](Levi/PencilInfinity.lean), [PencilVariation](Levi/PencilVariation.lean)

`flux_estimate` (private) · `flux_across` · `no_positive_residue`

## [PencilStraightening](Levi/PencilStraightening.lean) — From boundary coordinates to the collar construction

Direct project dependencies: [PencilBoundary](Levi/PencilBoundary.lean), [PencilExistence](Levi/PencilExistence.lean)

`straightProfile_equation` · `straight_harmonic` (private) · `core_cutoff` (private) · `on_collar` (private) · `extend` · `solve`

## [PencilSubmersion](Levi/PencilSubmersion.lean) — The scalar holomorphic model of a Levi-flat hypersurface

Direct project dependencies: [PencilSubmersionBase](Levi/PencilSubmersionBase.lean)

`coordinate` (private) · `inverse` (private) · `patch` (private) · `analytic` · `AnalyticLeviFlat.submersion` · `submersion_iff_analytic`

## [PencilSubmersionBase](Levi/PencilSubmersionBase.lean)

Direct project dependencies: [PencilAnalyticPatch](Levi/PencilAnalyticPatch.lean)

## [PencilSurfaceExtension](Levi/PencilSurfaceExtension.lean) — Holomorphic extension of a real analytic surface parameter

Direct project dependencies: [PencilCurveExtension](Levi/PencilCurveExtension.lean)

`norm_axis` (private) · `norm_proj` (private) · `proj_real` (private) · `decompose` (private) · `diagonal` (private) · `coeff_bound` (private) · `positive` (private) · `extension` · `real_surface_extension`

## [PencilSurfaceIdentity](Levi/PencilSurfaceIdentity.lean) — Uniqueness on a real bidisc and isolated zeros

Direct project dependencies: [PencilAnalyticBoxes](Levi/PencilAnalyticBoxes.lean), [ReducedExtension](Levi/ReducedExtension.lean)

`real_bidisc_identity` · `vanishing_pair` (private) · `regular_from_surface`

## [PencilSurfaceKernel](Levi/PencilSurfaceKernel.lean) — Tangency of a saturated hypersurface to the projective kernel

Direct project dependencies: [BoxSmooth](Levi/BoxSmooth.lean), [StraightProjective](Levi/StraightProjective.lean)

`transverse_kernel` (private) · `defining_kernel`

## [PencilSurfacePatch](Levi/PencilSurfacePatch.lean) — A totally real analytic surface in a regular real hypersurface

Direct project dependencies: [PencilAnalyticCurve](Levi/PencilAnalyticCurve.lean), [PencilSurfaceExtension](Levi/PencilSurfaceExtension.lean)

`phase_kernel` (private) · `surface_frame` (private) · `surface_chart` (private) · `surface_extension` (private) · `derivative_on_frame` (private) · `real_surface_patch`

## [PencilSurfaceRegular](Levi/PencilSurfaceRegular.lean) — An invariant real analytic hypersurface avoids the singular locus

Direct project dependencies: [PencilSurfaceIdentity](Levi/PencilSurfaceIdentity.lean), [PencilSurfacePatch](Levi/PencilSurfacePatch.lean), [PencilSurfaceTangent](Levi/PencilSurfaceTangent.lean), [PencilDefining](Levi/PencilDefining.lean)

`extend_on_slice` (private) · `AnalyticHypersurface.regular_compact`

## [PencilSurfaceTangent](Levi/PencilSurfaceTangent.lean) — A real analytic conormal relation across singularities

Direct project dependencies: [PencilSurfaceKernel](Levi/PencilSurfaceKernel.lean), [PencilComplexCovector](Levi/PencilComplexCovector.lean)

`defining_tangent`

## [PencilSurvival](Levi/PencilSurvival.lean) — Limits on a component of the limiting cut

Direct project dependencies: [PencilComparison](Levi/PencilComparison.lean)

`InteriorLimit.values` · `InteriorLimit.solution` · `InteriorLimit.unique` · `Precompact.converges`

## [PencilSurvivor](Levi/PencilSurvivor.lean) — Interior convergence and continuity for the constructed pencil

Direct project dependencies: [PencilSurvivorProfile](Levi/PencilSurvivorProfile.lean), [PencilSideBoundsExtra](Levi/PencilSideBoundsExtra.lean)

`RealBoxes.fiberControl` · `local_jet` · `local_continuous`

## [PencilSurvivorCore](Levi/PencilSurvivorCore.lean) — The interior chart of a surviving cut

Direct project dependencies: [PencilSurvivorSides](Levi/PencilSurvivorSides.lean), [PencilSpatialCharts](Levi/PencilSpatialCharts.lean), [PencilTransport](Levi/PencilTransport.lean)

`AtCenter.isolated_omitted` · `outside` (private) · `chart_cont` (private) · `collar_change` (private) · `regular` (private) · `of_frame` (private) · `choose_side` (private) · `affine` · `factor` (private) · `omitted` · `_root_.Levi.ConePencil.InteriorChart.continuousAt`

## [PencilSurvivorCover](Levi/PencilSurvivorCover.lean) — A section of a covering of the projective plane

Direct project dependencies: [Affine](Levi/Affine.lean)

`chart_overlap` (private) · `covering_section`

## [PencilSurvivorDistinguished](Levi/PencilSurvivorDistinguished.lean) — Both sides meet the distinguished member

Direct project dependencies: [PencilSurvivorSides](Levi/PencilSurvivorSides.lean)

`exchange_apply` (private) · `exchange_twice` (private) · `exchange_proj_twice` (private) · `exchange_affine` (private) · `RealBoxes.distinguished_straightening` · `RealBoxes.distinguished_sides`

## [PencilSurvivorProfile](Levi/PencilSurvivorProfile.lean) — A common collar at every real point of a limiting fiber

Direct project dependencies: [PencilSurvivorCore](Levi/PencilSurvivorCore.lean), [PencilMorsePiece](Levi/PencilMorsePiece.lean), [PencilMorseFrame](Levi/PencilMorseFrame.lean)

`RealBoxes.collar_frame` · `slice` (private) · `isolated` (private) · `radius` (private) · `disk_estimate` (private) · `estimate` (private) · `profile`

## [PencilSurvivorSeparation](Levi/PencilSurvivorSeparation.lean) — Two sides of a smooth hypersurface in the projective plane

Direct project dependencies: [PencilSurvivorSigns](Levi/PencilSurvivorSigns.lean), [PencilSides](Levi/PencilSides.lean)

`specification` (private) · `unique` (private) · `good_of_local` (private) · `global_exists` · `SmoothLeviFlat.pencilSides`

## [PencilSurvivorSides](Levi/PencilSurvivorSides.lean) — A transverse crossing on every limiting member

Direct project dependencies: [PencilSides](Levi/PencilSides.lean), [PencilOrdinaryBoundary](Levi/PencilOrdinaryBoundary.lean)

`AtCenter.isolated_affine` · `RealBoxes.ordinary_near` · `RealBoxes.limiting_sides`

## [PencilSurvivorSigns](Levi/PencilSurvivorSigns.lean) — Local side labels at a smooth hypersurface

Direct project dependencies: [Smooth](Levi/Smooth.lean), [PencilSurvivorCover](Levi/PencilSurvivorCover.lean)

`opened` · `cancel` · `local_sign` (private) · `local_exists` · `half_connected` (private) · `compare` (private) · `transition`

## [PencilSwitch](Levi/PencilSwitch.lean) — Switching the projective chart in the pencil

Direct project dependencies: [PencilDivisor](Levi/PencilDivisor.lean), [PencilTransition](Levi/PencilTransition.lean)

`switchUnit_vertical` · `switch_density` (private) · `switchW_analytic` (private) · `switchW_diff` (private) · `switch_hom` (private) · `switch_radial` (private) · `switch_coeff` (private) · `switch_chart` (private) · `finite_switch` · `center_switch`

## [PencilTheorem](Levi/PencilTheorem.lean) — The cone metric theorem in projective coordinates

Direct project dependencies: [PencilAnalyticConclusion](Levi/PencilAnalyticConclusion.lean), [PencilSurfaceRegular](Levi/PencilSurfaceRegular.lean), [PencilAnalyticSlice](Levi/PencilAnalyticSlice.lean), [PencilSubmersion](Levi/PencilSubmersion.lean), [PencilSaturatedTangency](Levi/PencilSaturatedTangency.lean), [RealPlaque](Levi/RealPlaque.lean)

`no_invariant_hypersurface` · `no_real_analytic_levi_flat` · `no_real_analytic_plaques`

## [PencilTrace](Levi/PencilTrace.lean) — Integral traces through collisions of tangencies

Direct project dependencies: [PencilVariation](Levi/PencilVariation.lean)

`restrict_box` (private) · `chart_apply` (private) · `chart_circle` (private) · `chart_dist` (private) · `chart_maps` (private) · `disk_integral` (private) · `unit_cont` (private) · `chart_cont` (private) · `transform` (private) · `shift` (private) · `radial_integral` (private) · `disk_green` · `boundary_avoids` (private) · `pole_hol` (private) · `pole_integral` (private) · `clusterTrace_eq` · `SimpleCluster.equation_11` · `compact_param` (private) · `continuous_clusterTrace` · `cluster_limit` · `ClusterData.has_limit`

## [PencilTransition](Levi/PencilTransition.lean) — Comparing contact coefficients on overlapping charts

Direct project dependencies: [PencilProjective](Levi/PencilProjective.lean)

`metricDerivative_fiberU` · `moving_frame` · `target_root` · `chart_diff` (private) · `W_diff` (private) · `dZ` (private) · `pullP_diff` (private) · `pullQ_diff` (private) · `sourceP` · `sourceQ` · `dchart` (private) · `dcomp` (private) · `jet` · `vertical_zero` (private) · `target_simple` · `punctured` (private) · `pullU_diff` (private) · `adjusted_diff` (private) · `log_density` · `metric_pull` (private) · `coeff_pull` (private) · `pullback` · `frameCorrection_analytic` · `adjusted` (private) · `correction_ring` (private) · `correction` (private) · `frame_corrected` · `frame` · `moving_corrected` · `moving` · `ChartTransition.center`

## [PencilTransport](Levi/PencilTransport.lean) — Transport of the limiting fiber jet

Direct project dependencies: [PencilInterior](Levi/PencilInterior.lean), [PencilClusters](Levi/PencilClusters.lean)

`near` (private) · `change_germ` (private) · `coordinates` (private) · `interior_regular` (private) · `chain_rule` (private) · `directional` (private) · `limit`

## [PencilTwoRegions](Levi/PencilTwoRegions.lean) — A difference estimate without extending the leafwise motion

Direct project dependencies: [ConePotential](Levi/ConePotential.lean), [PencilParameter](Levi/PencilParameter.lean)

`core_inside` · `compact` · `inner_open` · `collar_inside` · `edge` · `collar_bound` · `core_bound` · `estimates`

## [PencilVariation](Levi/PencilVariation.lean) — Variation of the cone metric along the pencil

`dbar_congr` · `dz_congr` · `dbar_hol` · `dz_hol` · `dbar_mul` · `dbar_add` · `dbar_sub` · `dbar_div_hol` · `dbar_sum` · `dbar_linear` · `dbar_graph` · `dbar_coeff` · `Regular.graph` · `Regular.derivative` · `moving_sum` · `dz_mul` · `dz_sub` · `dbar_conj` · `dz_conj` · `dz_exp_two` · `dz_source` · `variation_dbar` · `variation_eq` · `flux_eq` · `variation_pole` · `regularBar_value` · `trace_dbar` · `trace_cutoff_dbar` · `hol_of_dbar_zero` · `traceNumerator_dbar` · `trace_single` (private) · `trace_regular` · `source_ofReal`

## [PencilWindows](Levi/PencilWindows.lean) — Localizing the canonical sum near a critical parameter

Direct project dependencies: [PencilCover](Levi/PencilCover.lean), [PencilBranches](Levi/PencilBranches.lean), [PencilContact](Levi/PencilContact.lean), [PencilClusters](Levi/PencilClusters.lean)

`AtCenter.finite` · `AtCenter.limit_of_disks` · `BoundaryContact.disk_limit`

## [PerfectSection](Levi/PerfectSection.lean) — Perfect hyperplane and hypersurface sections

Direct project dependencies: [AlgebraicObstruction](Levi/AlgebraicObstruction.lean)

`minimum_on_disc` (private) · `zeros_persist` · `LiftedBoxes.single_of_isolated_zero` · `LiftedBoxes.perfect_section` · `LiftedBoxes.infinite_section` · `Presents.perfect_section` · `Presents.finite_tangencies` · `Presents.infinite_transverse`

## [Plane](Levi/Plane.lean) — Flat Laplacian on the transverse plane

Direct project dependencies: [Transverse](Levi/Transverse.lean)

## [PlaneCutoffs](Levi/PlaneCutoffs.lean) — Transverse cutoffs without a complete metric or a covering

Direct project dependencies: [DistanceCut](Levi/DistanceCut.lean), [BoxCutoffs](Levi/BoxCutoffs.lean), [DensityContinuous](Levi/DensityContinuous.lean)

`unit_outside` · `unit_dist_bound` · `density_distance` · `plane_cut_control` · `plane_cutoffs`

## [PlaneEnergy](Levi/PlaneEnergy.lean) — Local energy from the transverse curvature equation

Direct project dependencies: [Truncate](Levi/Truncate.lean), [Plane](Levi/Plane.lean)

`cutoff` (private) · `bound_norm` (private) · `dir_int` (private) · `err_int` (private) · `err_nonneg` (private) · `off_support` (private) · `dir_formula` (private) · `flux_safe` (private) · `dir_safe` (private) · `lower` (private) · `mixed` (private) · `local_zero` (private) · `div_zero` (private) · `flux_compact` (private) · `flux_smooth` (private) · `div_int` (private) · `nonneg` (private) · `limit_eventually` (private) · `limit_integrable` (private) · `limit_lower` (private) · `lap_congr` (private) · `extend` (private) · `plane_energy`

## [PlaqueCompact](Levi/PlaqueCompact.lean) — Plaque estimates on every smaller box

Direct project dependencies: [ProjectivePlaque](Levi/ProjectivePlaque.lean)

`plaqueBounds_mono` (private) · `plaqueBounds_union` (private) · `plaqueBounds_smooth` (private) · `BoxEnergy.compact`

## [PlaqueEquation](Levi/PlaqueEquation.lean) — Removing the scalar forcing term in (5.2)

Direct project dependencies: [ManuscriptGluing](Levi/ManuscriptGluing.lean), [ClassicalPlaque](Levi/ClassicalPlaque.lean)

`smooth_corrected_error` · `smooth_plaque` · `corrected_laplacian` · `div_plaque`

## [PlaqueFirst](Levi/PlaqueFirst.lean) — First energy in an adapted box, equation (5.1)

Direct project dependencies: [PlaqueEquation](Levi/PlaqueEquation.lean), [DeletedInterior](Levi/DeletedInterior.lean), [LengthLimit](Levi/LengthLimit.lean), [BoxEnergyTransfer](Levi/BoxEnergyTransfer.lean)

`energy_square_bound` (private) · `energy_potential_bound` (private) · `first_energy_sum` (private) · `first_energy`

## [PlaqueGraph](Levi/PlaqueGraph.lean) — The transverse graph of a smooth family of holomorphic plaques

Direct project dependencies: [GraphParameter](Levi/GraphParameter.lean)

`regular` (private) · `has_graph`

## [PlaqueIntegrable](Levi/PlaqueIntegrable.lean) — Integrability from a pointwise estimate on the deleted flow boxes

Direct project dependencies: [GlobalEnergyTransfer](Levi/GlobalEnergyTransfer.lean), [Complement](Levi/Complement.lean)

`plaqueMajorant_integrable` · `PlaqueBound.integrable`

## [PlaqueInterior](Levi/PlaqueInterior.lean) — Interior form of Proposition 5.2

Direct project dependencies: [PlaqueLimit](Levi/PlaqueLimit.lean)

`step_bound` (private) · `apply_bound` (private) · `Fields.coeff` · `derivative_direction` · `steps` (private) · `Weak.interior`

## [PlaqueLift](Levi/PlaqueLift.lean) — The smooth splitting estimate in (6.6)

Direct project dependencies: [PlaqueIntegrable](Levi/PlaqueIntegrable.lean)

`coefficient_bound` (private) · `lift_summand` (private) · `bound_terms` (private) · `plaqueLift_bound`

## [PlaqueLimit](Levi/PlaqueLimit.lean) — Removing the transverse cutoff in (5.4)

Direct project dependencies: [PlaqueWeak](Levi/PlaqueWeak.lean)

`remove_cutoffs` · `comparison` · `fixed_integrable` · `Weak.plaque_test` · `Weak.plaque_energy`

## [PlaqueProjection](Levi/PlaqueProjection.lean) — Choosing a horizontal direction in a smooth Levi-flat patch

Direct project dependencies: [PlaqueGraph](Levi/PlaqueGraph.lean)

`embed_smooth` · `centered_apply` · `centered_hol` · `centered_inv` · `centered_smooth` · `affine_immersion` · `choose_axis` · `chart_domain` · `affine_graph`

## [PlaqueTest](Levi/PlaqueTest.lean) — Proposition 5.2, testing the translated equation

Direct project dependencies: [Translation](Levi/Translation.lean)

`flux_split` (private) · `Coeff.flux_bounds` · `Coeff.potential_bound` · `core` (private) · `collar` (private) · `divided_eq` · `Coeff.test`

## [PlaqueTheorem](Levi/PlaqueTheorem.lean) — Proposition 5.2 for a deleted transverse domain

Direct project dependencies: [DeletedInterior](Levi/DeletedInterior.lean), [EllipticFields](Levi/EllipticFields.lean)

`proposition_5_2`

## [PlaqueWeak](Levi/PlaqueWeak.lean) — Translating compact tests of the scalar divergence equation

Direct project dependencies: [PlaqueTest](Levi/PlaqueTest.lean)

`translate_support` (private) · `shifted_zero` (private) · `Weak.translated` · `Weak.difference` · `test_support` · `test_compact` · `lip_mul` (private) · `test_lipschitz` · `test_differential`

## [Polarization](Levi/Polarization.lean) — Polarization along projective disc lifts

Direct project dependencies: [Projective](Levi/Projective.lean)

`left` · `reflect` (private) · `reflected` · `disc` · `polarize` · `polynomial` · `finite_sum` · `hermitian`

## [PolynomialZero](Levi/PolynomialZero.lean) — A polynomial projective one-form has a singular point

`triple` (private) · `cofactor` (private) · `syzygy` · `cancel_power` (private) · `cancel_one` · `cancel_two` · `euler_at_origin` · `no_cross` · `some_coordinate` · `singular_of_identity` · `singular`

## [ProductRemainder](Levi/ProductRemainder.lean) — Product rule remainders in Lemma 3.3

`product_remainder_bound`

## [Projective](Levi/Projective.lean) — The complex projective plane

`mk_surjective` · `nonzero_coord` · `nonzero_of_coord` · `weight_pos` · `weight_ne` · `weight_smul` · `proj_smul` · `proj_diag_ne` · `proj_ratio` · `mk_eq_iff` · `continuous_weight` · `continuousAt_proj` · `sphere_ne` · `sphere_image` · `continuous_unit` · `unit_surjective`

## [ProjectiveBarriers](Levi/ProjectiveBarriers.lean) — Scalar barriers on the projective plane

Direct project dependencies: [Source](Levi/Source.lean), [FSPositive](Levi/FSPositive.lean)

`Initial.comparison_bound` · `Initial.nonintegrable` · `Initial.source_mass` · `Initial.barriers`

## [ProjectiveClosure](Levi/ProjectiveClosure.lean) — Leaf closures in the presence of an invariant projective line

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean), [Hyperplane](Levi/Hyperplane.lean), [Affine](Levi/Affine.lean)

`lifted_of_affine` · `LiftedBoxes.discs` · `Presents.discs` · `Presents.polar` · `Presents.no_regular_compact` · `Presents.no_exceptional` · `Presents.leaf_closure` · `Presents.no_levi_flat`

## [ProjectiveCutoffs](Levi/ProjectiveCutoffs.lean) — Cutoffs on the complement in the projective plane

Direct project dependencies: [ProjectiveDistance](Levi/ProjectiveDistance.lean)

`Presents.global_control` · `metric_cutoffs` · `Background.metric_cutoffs`

## [ProjectiveDistance](Levi/ProjectiveDistance.lean) — A global logarithmic distance bound

Direct project dependencies: [BoxMetric](Levi/BoxMetric.lean), [PlaneCutoffs](Levi/PlaneCutoffs.lean), [WeightComparison](Levi/WeightComparison.lean)

`projector_norm_le_one` · `projector_dist_le_two` · `dist_to_set_le_two` · `dist_transfer` (private) · `Presents.puncture_control`

## [ProjectiveFoliation](Levi/ProjectiveFoliation.lean) — Projective foliations and continuation along a tangent curve

Direct project dependencies: [Projective](Levi/Projective.lean), [FlowBox](Levi/FlowBox.lean), [LineZero](Levi/LineZero.lean)

`point_eq` · `continuousAt_point` · `Form.Invariant.zero` · `local_const` (private) · `Presents.continue_curve` · `Presents.avoids_line`

## [ProjectiveLift](Levi/ProjectiveLift.lean) — Equation (6.6) for the solution of the scalar equation

Direct project dependencies: [FrameField](Levi/FrameField.lean), [PlaqueLift](Levi/PlaqueLift.lean)

`lift_pair_bound` (private) · `Background.cost_bound` · `Background.equation_6_6` · `FrameField.finite_of_lift`

## [ProjectiveLimit](Levi/ProjectiveLimit.lean) — Diagonal subsequences on the open complement in CP²

Direct project dependencies: [SmoothLimit](Levi/SmoothLimit.lean)

`affineOutside_open` · `affineOutside_mem` · `ChartBounds.extract` · `smooth_at` · `action`

## [ProjectiveLocus](Levi/ProjectiveLocus.lean) — Projective zero loci and regular leaf closures

Direct project dependencies: [NoEquation](Levi/NoEquation.lean), [CompactCurve](Levi/CompactCurve.lean), [EntireZero](Levi/EntireZero.lean)

`Presents.singular` · `mem_zeros` · `zeros_closed` · `mem_zero_scalar` · `Presents.meets` · `Presents.restrict_zeros` · `Presents.invariant_critical` · `Presents.closure_of_regular_curve` · `critical_locus` · `Presents.all_critical`

## [ProjectivePlaque](Levi/ProjectivePlaque.lean) — The corrected projective potential in Proposition 5.2

Direct project dependencies: [PlaqueTheorem](Levi/PlaqueTheorem.lean), [PlaqueFirst](Levi/PlaqueFirst.lean), [TransverseTheorem](Levi/TransverseTheorem.lean)

`Background.box_energy`

## [ProjectiveTools](Levi/ProjectiveTools.lean) — Representatives and affine coordinates on the projective plane

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean), [Affine](Levi/Affine.lean)

`point_smul` · `liftP_ne` · `point_liftP` · `liftP_smul` · `chart_point`

## [ProjectiveWeight](Levi/ProjectiveWeight.lean) — The projective cutoff weight near a deleted plaque

Direct project dependencies: [ProjectiveCutoffs](Levi/ProjectiveCutoffs.lean), [ProjectivePlaque](Levi/ProjectivePlaque.lean), [PlaqueIntegrable](Levi/PlaqueIntegrable.lean)

`offTrace_symm_tendsto` · `upper_weight` · `plaque_regular`

## [ProxyWeight](Levi/ProxyWeight.lean) — A continuous weight from the transverse densities

Direct project dependencies: [BoxPartition](Levi/BoxPartition.lean), [Gluing](Levi/Gluing.lean)

`boxDensity_continuousAt` · `envelope_continuous` · `envelope_ge_one` · `le_envelope` · `positive_weight` · `envelope_growth`

## [RankOne](Levi/RankOne.lean) — Obtaining the numerical hypotheses for the minimal set argument

Direct project dependencies: [Conclusions](Levi/Conclusions.lean)

`repr` · `pair` · `isotropic` · `orthogonal` · `transfer` · `no_positive_cycle` · `bott_square` · `impossible` · `Geometry.normal` · `Geometry.positive` · `Geometry.no_compact` · `Geometry.singular` · `exclude` · `closures`

## [Ratio](Levi/Ratio.lean) — Homogeneous sections on compact sets carrying holomorphic discs

Direct project dependencies: [Hyperplane](Levi/Hyperplane.lean)

`cone_smul` · `cone_mono` · `HasDiscs.restrict` · `cone_max` (private) · `disc_hol` (private) · `HasDiscs.negative` · `HasDiscs.level_strong` · `HasDiscs.level` · `proportional_ratio` · `HasDiscs.lower` · `HasDiscs.same_degree_strong` · `HasDiscs.same_degree`

## [RatioLimit](Levi/RatioLimit.lean) — Relative asymptotics from the weighted discrepancy

Direct project dependencies: [Transverse](Levi/Transverse.lean)

`weighted_ratio_bound` · `forcing_ratio_limit`

## [RatioWeights](Levi/RatioWeights.lean) — Comparison of uncorrected densities pulled back to a common point

Direct project dependencies: [LengthLimit](Levi/LengthLimit.lean)

`Transition.density_ratio` · `weight_ratio`

## [RationalSlope](Levi/RationalSlope.lean) — The single patch needed for Theorem B, via compact neighborhoods and dilations

Direct project dependencies: [ExtensionCriteria](Levi/ExtensionCriteria.lean), [TenGlobal](Levi/TenGlobal.lean)

`one_slope_extension`

## [RealAlgebraic](Levi/RealAlgebraic.lean) — Real polynomial equations on a smooth Levi-flat in the projective plane

Direct project dependencies: [SmoothDensity](Levi/SmoothDensity.lean), [SmoothDiscs](Levi/SmoothDiscs.lean), [Uniqueness](Levi/Uniqueness.lean), [DiscFactor](Levi/DiscFactor.lean), [Polarization](Levi/Polarization.lean)

`SmoothLeviFlat.core_inclusion` · `polar_core` · `SmoothLeviFlat.real_dense` · `no_real_algebraic`

## [RealConormal](Levi/RealConormal.lean) — A projective conormal from the smooth defining functions

Direct project dependencies: [DirectionAgreement](Levi/DirectionAgreement.lean)

`normal_regular` · `annihilate` (private) · `coord_repr` (private) · `scale_point` (private) · `SmoothPatch.exists_conormal` · `ConormalAt.incident` · `cyclic_sum` · `ConormalAt.affine` · `SmoothLeviFlat.carries_of_conormal` · `SmoothLeviFlat.exists_conormal`

## [RealDense](Levi/RealDense.lean) — Hermitian equations on compact regular saturated sets

Direct project dependencies: [AlgebraicObstruction](Levi/AlgebraicObstruction.lean), [Polarization](Levi/Polarization.lean)

`LiftedBoxes.locus_of_plaque_germ` · `Presents.dense_plaque` · `Presents.real_dense` · `Presents.real_dense_compact` · `Presents.real_polynomial_zero`

## [RealPlaque](Levi/RealPlaque.lean) — Holomorphic plaque parameters from complex tangent planes

Direct project dependencies: [RealPlaqueInverse](Levi/RealPlaqueInverse.lean)

`transverse` · `normalized` · `near` · `complex_diff` · `analytic` · `toSmooth` · `RealPlaqueLeviFlat.toSmooth`

## [RealPlaqueBase](Levi/RealPlaqueBase.lean) — Real foliated charts with complex tangent planes

Direct project dependencies: [LineGerm](Levi/LineGerm.lean)

`real_diff` · `immersion` · `project_smooth` · `project_injective`

## [RealPlaqueInverse](Levi/RealPlaqueInverse.lean) — A smooth change of coordinates preserving the transverse parameters

Direct project dependencies: [RealPlaqueBase](Levi/RealPlaqueBase.lean), [RealPlaqueLinear](Levi/RealPlaqueLinear.lean)

`nearby` (private) · `change_exists`

## [RealPlaqueLinear](Levi/RealPlaqueLinear.lean) — Complex coordinates on a real plaque

Direct project dependencies: [LineGerm](Levi/LineGerm.lean)

`Stable.smul` · `injective_projection` (private) · `projection` · `diff`

## [Realize](Levi/Realize.lean) — Realizing first derivatives without global compactness

Direct project dependencies: [ProjectiveClosure](Levi/ProjectiveClosure.lean), [Ratio](Levi/Ratio.lean)

`realize_frozen_error` (private) · `realize_compare_lifts` (private) · `Presents.realize`

## [ReduceForm](Levi/ReduceForm.lean) — Removing common factors from a projective one-form

Direct project dependencies: [Least](Levi/Least.lean), [Isolated](Levi/Isolated.lean)

`quotient_radial` (private) · `lower_degree` (private) · `exists_reduced_factor` · `reduce`

## [Reduced](Levi/Reduced.lean) — Reduced forms and isolated singularities

Direct project dependencies: [Least](Levi/Least.lean), [Isolated](Levi/Isolated.lean)

`avoid_finite` · `Presents.reduced_of_finite` · `Presents.finite_singular_iff`

## [ReducedExtension](Levi/ReducedExtension.lean) — Regularity after reduction in §8

Direct project dependencies: [Targets](Levi/Targets.lean)

`scalar_zero_accumulates` · `cyclic_three` (private) · `Form.affinePair_zero_iff` · `Form.affinePair_diff` · `Presents.multiplier_ne` · `Presents.regular_of_factor` · `holomorphic_factor` · `Form.affinePair_eval` · `factor` · `unit_factor` · `regular` · `lifted_tangent` · `Form.tangent_of_agreement` · `Presents.regular_of_agreement` · `Presents.extends_of_agreement`

## [Reference](Levi/Reference.lean) — A positive reference integral on the projective plane

Direct project dependencies: [Projective](Levi/Projective.lean), [LocalStokes](Levi/LocalStokes.lean), [Applications](Levi/Applications.lean)

`denominator_pos` · `matrix_square` · `rho_pos` · `rho_continuous` · `rho_integrable` · `mass_positive` · `affine_mass` · `weight_integrable` · `weight_mass` · `integrable` · `integrable_outside` · `integral` · `positive` · `lift_ne` · `lift_continuous` · `affine_continuous` · `affine_injective` · `affine_measure`

## [ReferenceMetric](Levi/ReferenceMetric.lean) — From local expansions to the reference data of §§3–4

Direct project dependencies: [ForcingBound](Levi/ForcingBound.lean), [BudgetVolume](Levi/BudgetVolume.lean), [GlobalIntegrability](Levi/GlobalIntegrability.lean), [RatioLimit](Levi/RatioLimit.lean)

`Expansion.local_integral` · `Expansion.ratio` · `along_set` · `growth` · `ratio` · `forcing` · `comparison` · `source_mass`

## [Retain](Levi/Retain.lean) — From plaque germs to saturated sets

Direct project dependencies: [Ratio](Levi/Ratio.lean), [ProjectiveClosure](Levi/ProjectiveClosure.lean)

`contains_of_plaque_germs` · `regular_compact_of_plaque_germs` · `LiftedBoxes.retain`

## [RotateJac](Levi/RotateJac.lean) — Real Jacobian of a cyclic change of affine projective chart

Direct project dependencies: [Affine](Levi/Affine.lean)

`rotate_diff` · `rotate_fderiv` · `rotate_det`

## [ScalarComparison](Levi/ScalarComparison.lean) — Comparing the logarithmic scales of two distances

Direct project dependencies: [LogProfile](Levi/LogProfile.lean)

`inv_log_pos` · `log_scale_bound`

## [Scroll](Levi/Scroll.lean) — Local equations and strip monodromy of an elliptic scroll

`phase_translate` · `phase_zero_iff` · `horizontal_invariance` · `change_phase` · `level_invariant` · `level_mk` · `prescribe_imaginary_periods` · `balanced_residues` · `polar_plaque` · `plaque_holomorphic` · `polar_submersion` · `polar_foliated` · `polar_matches_regular` · `polar_lift_invariant` · `polar_fiber_in_closure` · `barrier_descends` · `barrier_nonneg` · `barrier_sublevel` · `barrier_deriv` · `barrier_second_deriv` · `levi_positive` · `imaginary_line_deriv` · `line_second_deriv` · `diskLevi_barrier` · `diskLevi_positive` · `sup_zmultiples` · `shifts_gcd` · `strip_orbit_count` · `one_or_two_orbits` · `two_orbits_iff` · `shifts_change_lifts`

## [SectionDimension](Levi/SectionDimension.lean) — Lower bounds for the Hausdorff measure of smooth Levi-flat sections

Direct project dependencies: [SmoothSection](Levi/SmoothSection.lean)

`chartFromMatrix_smooth` (private) · `SmoothPatch.lipschitz_coord` · `positive_of_projection` (private) · `SmoothLeviFlat.section_measure_at` · `SmoothLeviFlat.section_dimension_at` · `SmoothLeviFlat.section_measure` · `SmoothLeviFlat.section_dimension` · `no_smooth_of_small_section`

## [SheetCovering](Levi/SheetCovering.lean) — A covering criterion by local sections

`covering_surjective_of_nonempty` · `sections_eq` (private) · `evenlyCovered_of_sections`

## [ShellSeries](Levi/ShellSeries.lean) — Capacity of disjoint transitions

Direct project dependencies: [Complement](Levi/Complement.lean)

`plateau` (private) · `separated` (private) · `pair_off_diag` · `pair_diag` · `pair_exact` · `quadratic_exact` · `expand` · `absorb` (private) · `weighted_flux` (private) · `ref_weight` (private) · `monotone` (private) · `pointwise` · `weighted_bound` · `capacity` · `summable_of_gap` · `reciprocal_bound` · `harmonic_bound` · `growth` (private) · `superquadratic` · `residual_floor` · `residual_floor_linear` · `impossible_of_strips_linear`

## [ShiftApprox](Levi/ShiftApprox.lean) — Uniform approximation by the range of the shifted Laplacian

Direct project dependencies: [ConeDensity](Levi/ConeDensity.lean), [ConePolyPoisson](Levi/ConePolyPoisson.lean)

`lap_constant` (private) · `PolynomialAt.shifted_inverse` · `shifted_approx`

## [ShiftComparison](Levi/ShiftComparison.lean) — Maximum principle for the shifted comparison step

Direct project dependencies: [InteriorExhaustion](Levi/InteriorExhaustion.lean)

`AtMax.compare`

## [ShiftStability](Levi/ShiftStability.lean) — Uniform stability and contraction for the shifted projective equation

Direct project dependencies: [FSBackground](Levi/FSBackground.lean)

`smooth_continuous` (private) · `shift_one_sided` · `shift_stability` · `attainable_nonempty` · `attainable_step` · `nonlinear_of_shift`

## [ShiftedDomain](Levi/ShiftedDomain.lean) — Ordering the shifted Dirichlet solver on interior domains

Direct project dependencies: [LinearExhaustion](Levi/LinearExhaustion.lean), [ShiftComparison](Levi/ShiftComparison.lean)

`domainRhs_eq` · `domainRhs_out` · `Barriers.domainSolver` · `linear` · `corrected`

## [SlopeBounds](Levi/SlopeBounds.lean) — Projective contraction and the slope transition in §7

Direct project dependencies: [Closest](Levi/Closest.lean), [CompatibleRadius](Levi/CompatibleRadius.lean)

`normalFactor_pos` · `normalFactor_lt_one` · `verticalSq_le` · `axis_deriv` (private) · `unitary_vertical` · `unitary_contraction` · `line_bound` (private) · `quadratic_bound` · `width_pos` · `slopeMax_pos` · `MatrixBound.denominator` · `MatrixBound.slope` · `MatrixBound.slope_deriv` · `ProjectiveCharts.uniform` · `MovingCharts.uniform`

## [SlopePatch](Levi/SlopePatch.lean) — A connected collar and an affine slope patch

Direct project dependencies: [DirectionAgreement](Levi/DirectionAgreement.lean), [Source](Levi/Source.lean)

`slope_patch` · `connected_collar`

## [Smooth](Levi/Smooth.lean) — Smooth Levi-flat hypersurfaces in the projective plane

Direct project dependencies: [Retain](Levi/Retain.lean)

`base` · `in_source` · `in_set` · `varies` · `slice_cont` · `slice_analytic` · `lift_slice` · `SmoothLeviFlat.discs` · `const_of_deriv_near` (private) · `diff_of_composite` (private) · `reparam_analytic` · `reparam_pair` (private) · `LiftedBoxes.affine` · `SmoothPatch.plaque_germ` · `SmoothLeviFlat.regular_compact` · `Presents.tangent` · `Presents.smooth_regular_compact` · `Presents.no_smooth_levi_flat`

## [SmoothDensity](Levi/SmoothDensity.lean) — A smooth real hypersurface is Zariski dense

Direct project dependencies: [Smooth](Levi/Smooth.lean), [AlgebraicObstruction](Levi/AlgebraicObstruction.lean)

`linear_zero` (private) · `hypersurface_zero` (private) · `SmoothPatch.affine_zero` · `SmoothLeviFlat.derivative_zero` · `SmoothLeviFlat.dense_open` · `SmoothLeviFlat.dense_cone`

## [SmoothDiscs](Levi/SmoothDiscs.lean) — Holomorphic discs in a smooth Levi-flat and their common zero loci

Direct project dependencies: [Smooth](Levi/Smooth.lean)

`transverse_zero` (private) · `tangent_linear` (private) · `tangent_derivative` (private) · `analytic_projective` · `disc_transverse` · `tube` · `hol` · `cont` · `image` · `zero_slice` · `mem_core` · `near` · `core_of_slice` · `SmoothLeviFlat.core_closed` · `SmoothLeviFlat.core_retains` · `SmoothLeviFlat.core_discs` · `SmoothCore.zero` · `SmoothLeviFlat.core_zero`

## [SmoothFiniteGraph](Levi/SmoothFiniteGraph.lean) — Finite Taylor contact for actual smooth graphs

Direct project dependencies: [GraphExtension](Levi/GraphExtension.lean), [FiniteTransport](Levi/FiniteTransport.lean)

`Graph.jet_smooth` · `translate_deriv` (private) · `FiniteGraph.ofMoving` · `ChartContact.ofGraphs`

## [SmoothLimit](Levi/SmoothLimit.lean) — Identifying the smooth limit of the interior jets

Direct project dependencies: [InteriorBounds](Levi/InteriorBounds.lean)

`JetLimits.pointwise` · `JetLimits.smooth`

## [SmoothRealize](Levi/SmoothRealize.lean) — Realizing vectors tangent to a smooth Levi-flat on the projective cone

Direct project dependencies: [Smooth](Levi/Smooth.lean)

`SmoothPatch.lift_nonradial` · `tangent_span` (private) · `Form.Tangent.realize`

## [SmoothSection](Levi/SmoothSection.lean) — Local projections of projective sections of a smooth Levi-flat

Direct project dependencies: [SmoothDiscs](Levi/SmoothDiscs.lean), [CountableSection](Levi/CountableSection.lean)

`minimum_on_disc` (private) · `zero_nearby` (private) · `section_dichotomy` · `section_interval` · `SmoothLeviFlat.perfect_section` · `SmoothLeviFlat.uncountable_section_at` · `SmoothLeviFlat.uncountable_section` · `no_smooth_of_countable_section`

## [SmoothWeight](Levi/SmoothWeight.lean) — A smooth exhaustion weight and cutoffs without background data

Direct project dependencies: [TransverseTheorem](Levi/TransverseTheorem.lean), [ProjectiveCutoffs](Levi/ProjectiveCutoffs.lean)

`Presents.smooth_density` · `BoxPartition.smooth_envelope` · `BoxPartition.cutoffs` · `Presents.smooth_weight_of_leaf`

## [Source](Levi/Source.lean) — Transverse accumulation implies a nonintegrable source

Direct project dependencies: [ManuscriptA](Levi/ManuscriptA.lean), [LowerBarrier](Levi/LowerBarrier.lean)

`source_not_integrable`

## [SourceVolume](Levi/SourceVolume.lean) — Positive volume density on a subbox meeting a given plaque

Direct project dependencies: [BoxVolume](Levi/BoxVolume.lean)

`box_overlap` (private) · `Presents.box_ker_snd` · `Presents.boxJac_pos_of_leaf` · `Presents.boxJac_frequently_pos` · `Presents.box_volume_lower` · `Presents.sourceBox_of_local`

## [Stein](Levi/Stein.lean) — Two separate tests on a torus (Part VI)

Direct project dependencies: [Scroll](Levi/Scroll.lean)

`constant_of_separation` · `invariant_obstruction` · `compact_sublevels` · `scroll_exhaustion`

## [StraightAffine](Levi/StraightAffine.lean) — Analytic straightening in an affine plane

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`transverse_axis` (private) · `flow_inverse` (private) · `shrink_bidisk` (private) · `scaled_direction` (private) · `affine_straight`

## [StraightAtlas](Levi/StraightAtlas.lean) — Assembling the straightening charts

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`on_curve` · `overlap` · `transverse_change` · `straightening_of_boxes`

## [StraightDefs](Levi/StraightDefs.lean) — Local flow data for an affine polynomial field

Direct project dependencies: [ManuscriptBundle](Levi/ManuscriptBundle.lean), [BundleXiNorm](Levi/BundleXiNorm.lean)

## [StraightFlow](Levi/StraightFlow.lean) — The local complex flow from an analytic path equation

Direct project dependencies: [StraightTime](Levi/StraightTime.lean), [StraightIntegral](Levi/StraightIntegral.lean), [StraightImplicit](Levi/StraightImplicit.lean), [StraightPolynomial](Levi/StraightPolynomial.lean)

`rescaled` (private) · `endpoint_real` (private) · `analytic_flow` · `affine_flow`

## [StraightImplicit](Levi/StraightImplicit.lean) — An analytic fixed point equation on continuous paths

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`flatPath_analytic` · `shift_analytic` (private) · `shift_fderiv` (private) · `rhs_analytic` (private) · `shift_eq` (private) · `implicit_paths`

## [StraightIntegral](Levi/StraightIntegral.lean) — Integration and time rescaling on the path space

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`extendTime_cont` (private) · `intPath_deriv` (private) · `prim_bound` (private) · `prim_apply` · `prim_norm_le` · `prim_zero` · `prim_deriv` · `time_mul_cont` · `dilate_apply` · `dilate_cont` · `dilate_one` · `prim_dilate`

## [StraightPolynomial](Levi/StraightPolynomial.lean) — Analyticity of the affine vector field on continuous paths

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean), [ReducedExtension](Levi/ReducedExtension.lean)

`vector_cont` · `vector_ne_iff` · `path_coord` (private) · `path_polynomial` (private) · `pathField_analytic`

## [StraightProjective](Levi/StraightProjective.lean) — Passage from an affine straightening to a projective flow box

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`chart_normalize` · `chart_variation` · `rep_variation` (private) · `affine_covector` · `transverse_multiple` (private) · `projective_box`

## [StraightTime](Levi/StraightTime.lean) — From continuous paths to the complex time derivative

Direct project dependencies: [StraightDefs](Levi/StraightDefs.lean)

`finish_analytic` · `shorten_one` · `time_deriv` · `endpoint_deriv` · `fill_time`

## [Straighten](Levi/Straighten.lean) — Straightening the real transversal (Part IV, p. 6)

`A_ne_zero` · `H_norm` · `H_mem` · `H_zero` · `H_hol` · `H_deriv` · `G_deriv` · `increment` · `choose_radius` · `step` · `G_bound` · `convergence` · `analytic_limit` · `real_limit` · `equality_of_germs` · `straighten`

## [TangentPath](Levi/TangentPath.lean) — Reachability for a homogeneous 1-form without choosing charts

Direct project dependencies: [ProjectiveFoliation](Levi/ProjectiveFoliation.lean)

`Travel.trans`

## [Targets](Levi/Targets.lean) — The two questions and proved reductions in the projective plane

Direct project dependencies: [RealAlgebraic](Levi/RealAlgebraic.lean), [RealDense](Levi/RealDense.lean), [PerfectSection](Levi/PerfectSection.lean), [Reduced](Levi/Reduced.lean), [Complement](Levi/Complement.lean)

`SmoothLeviFlat.realDense` · `Presents.realDense` · `Presents.no_smooth_of_curve` · `Presents.no_smooth_low_degree` · `Presents.counterexample` · `minimal_iff_closures` · `SmoothLeviFlat.obstructs_minimal` · `smooth_of_extension` · `minimal_iff_restricted` · `ObstructionClass.test_bound`

## [TaylorPolynomial](Levi/TaylorPolynomial.lean) — Homogeneous polynomials from diagonal Taylor coefficients

Direct project dependencies: [Projective](Levi/Projective.lean)

`exists_taylorPolynomial`

## [TenAtlas](Levi/TenAtlas.lean) — Finite bidisks controlling every boundary circle

Direct project dependencies: [TenAtlasLocal](Levi/TenAtlasLocal.lean)

`compact_boundaries` · `atlas`

## [TenAtlasLocal](Levi/TenAtlasLocal.lean) — Geometric charts for the pseudoconcave neighborhood

Direct project dependencies: [TenDefs](Levi/TenDefs.lean), [TenTubeBase](Levi/TenTubeBase.lean)

`room_open` (private) · `shrink` (private) · `bidisk` · `small_shift` (private) · `uniform_shift` (private) · `perturb` (private) · `disk_at`

## [TenCount](Levi/TenCount.lean) — Simultaneously satisfying the jet count and the maximum principle estimate

Direct project dependencies: [TenDefs](Levi/TenDefs.lean)

`decay` (private) · `count`

## [TenDefs](Levi/TenDefs.lean) — Local polynomials and tests on compact neighborhoods

Direct project dependencies: [LineGerm](Levi/LineGerm.lean), [ProjectiveTools](Levi/ProjectiveTools.lean), [Algebraicity](Levi/Algebraicity.lean)

`Poly.pow` · `Poly.sub` · `Poly.sum`

## [TenDilation](Levi/TenDilation.lean) — Detection of rationality by dilations

Direct project dependencies: [TenMinor](Levi/TenMinor.lean), [TenRadial](Levi/TenRadial.lean), [TenPolynomial](Levi/TenPolynomial.lean)

`smul_disk` · `rational_of_dilate` · `radial_analytic` · `radial_taylor` · `derivative_sum` (private) · `polynomial_values`

## [TenDual](Levi/TenDual.lean) — Uniform affine representatives for the moving dual points

Direct project dependencies: [TenDualMove](Levi/TenDualMove.lean)

`bounded_rep` (private) · `at_lift` (private) · `dual_diff` · `local_read` (private) · `readable`

## [TenDualMove](Levi/TenDualMove.lean) — Dilation in one fixed affine chart

Direct project dependencies: [TenDefs](Levi/TenDefs.lean), [TenTubeBase](Levi/TenTubeBase.lean)

`dil_smul` (private) · `moved_point` · `moved_affine` · `moved_one` · `moved_tendsto` · `dil_ne` · `dil_diff`

## [TenGlobal](Levi/TenGlobal.lean) — Rationality on an affine ball via compact neighborhoods and dilations

Direct project dependencies: [TenIndependent](Levi/TenIndependent.lean), [TenGrid](Levi/TenGrid.lean), [TenDual](Levi/TenDual.lean), [TenAtlas](Levi/TenAtlas.lean), [TenSlope](Levi/TenSlope.lean), [TenMaximum](Levi/TenMaximum.lean), [TenCount](Levi/TenCount.lean), [TenRational](Levi/TenRational.lean), [TenTube](Levi/TenTube.lean)

`normalized_over` (private) · `block_relation` (private) · `dependent_blocks` (private) · `rational_slope` · `slope_germs_of_discs` · `slope_germs`

## [TenGrid](Levi/TenGrid.lean) — Homogeneous grid sections for a family of slopes

Direct project dependencies: [TenSection](Levi/TenSection.lean)

`axes_diff` (private) · `axes_hom` (private) · `axes_rep` (private) · `eval_diff` (private) · `den_prod_diff` (private) · `component_eq`

## [TenHorizontal](Levi/TenHorizontal.lean) — Horizontal divided differences on the bidisk

Direct project dependencies: [Algebraicity](Levi/Algebraicity.lean), [LineGerm](Levi/LineGerm.lean)

`horiz_step` · `horiz_hol` (private) · `horiz_bound` (private) · `horiz_approaches` (private) · `vertical_hol` · `horiz_cont`

## [TenIndependent](Levi/TenIndependent.lean) — Independent blocks of dilated functions in the absence of rationality

Direct project dependencies: [TenDilation](Levi/TenDilation.lean)

`nonzero_scale` (private) · `use_relation` (private) · `enlarge` · `independent_cons` (private) · `many_blocks`

## [TenJets](Levi/TenJets.lean) — Simultaneous jet cancellation in dimension two

Direct project dependencies: [TenHorizontal](Levi/TenHorizontal.lean)

`continuous_sum_at` (private) · `shift_ball` (private) · `factor_line` (private) · `zero_of_factor` (private) · `bidisk_bound` · `kill_jets`

## [TenMaximum](Levi/TenMaximum.lean) — A quadratic bound for the number of independent sections

Direct project dependencies: [TenMaximumLift](Levi/TenMaximumLift.lean), [TenJets](Levi/TenJets.lean)

`maximum_bidisk` (private) · `disk_bound` (private) · `vanish_of_half_bound` (private) · `dim_section`

## [TenMaximumLift](Levi/TenMaximumLift.lean) — Comparing section values on local lifts

Direct project dependencies: [TenSection](Levi/TenSection.lean)

`lift_ne` (private) · `scalar` (private) · `scale_le` (private) · `blend_smul` (private) · `Framed.compare` · `Framed.vanish` · `nice_lifts` · `eval_diff` · `blend_diff`

## [TenMinor](Levi/TenMinor.lean) — Holomorphic dependence from pointwise relations on an open patch

Direct project dependencies: [TenMinorTaylor](Levi/TenMinorTaylor.lean)

`cross_sum` (private) · `finite_dependence` (private) · `analytic_dependence`

## [TenMinorTaylor](Levi/TenMinorTaylor.lean) — Taylor propagation of linear conditions

`poly_identity_radius` · `poly_identity`

## [TenPolynomial](Levi/TenPolynomial.lean) — A polynomial grid and polynomial Taylor coefficients in the dilation variable

Direct project dependencies: [TenDefs](Levi/TenDefs.lean)

`Poly.dilate` · `Poly.prod` · `grid_poly` · `grid_nontrivial` · `diff` · `add` · `mul` · `scalar` · `fixed` · `sum`

## [TenRadial](Levi/TenRadial.lean) — The derivative of each radial order is a polynomial in the direction

Direct project dependencies: [TenRadialPoly](Levi/TenRadialPoly.lean)

`inv_at_infinity` (private) · `lower_order` (private) · `interpolate` (private) · `along` · `radial_poly`

## [TenRadialLimit](Levi/TenRadialLimit.lean) — Iterated differentiation on complex lines

Direct project dependencies: [NineBounds](Levi/NineBounds.lean)

`deriv_cont` · `variation` (private) · `deriv_first` · `deriv_regular` · `iterated_regular`

## [TenRadialPoly](Levi/TenRadialPoly.lean) — Radial derivatives, homogeneity, and polynomial interpolation

Direct project dependencies: [TenDefs](Levi/TenDefs.lean), [TenRadialLimit](Levi/TenRadialLimit.lean)

`scaling` (private) · `homogeneous` · `linewise`

## [TenRational](Levi/TenRational.lean) — Clearing an affine polynomial ratio at the cone vertex

Direct project dependencies: [TenDefs](Levi/TenDefs.lean), [ClearedSlope](Levi/ClearedSlope.lean)

`coordinate` (private) · `Poly.lifted` (private) · `rational_germs`

## [TenSection](Levi/TenSection.lean) — Sections of a product of projective planes

Direct project dependencies: [TenDefs](Levi/TenDefs.lean)

## [TenSlope](Levi/TenSlope.lean) — A holomorphic affine slope on a ball

Direct project dependencies: [TenDefs](Levi/TenDefs.lean), [SlopePatch](Levi/SlopePatch.lean), [ClearedSlope](Levi/ClearedSlope.lean)

`slope_ball`

## [TenTube](Levi/TenTube.lean) — Compact neighborhoods with inward holomorphic discs

Direct project dependencies: [TenTubeBase](Levi/TenTubeBase.lean), [Hyperplane](Levi/Hyperplane.lean), [Smooth](Levi/Smooth.lean)

`disc_lift` (private) · `inward` (private) · `tube_of_discs` · `tube`

## [TenTubeBase](Levi/TenTubeBase.lean) — Small tubes around a compact set in the projective plane

Direct project dependencies: [NineBounds](Levi/NineBounds.lean), [NineWeight](Levi/NineWeight.lean)

`row_ne` · `row_analytic` · `row_smul` · `point_scalar` · `thick_small` · `displaced_mem` · `local_section` (private) · `displaced_interior`

## [Transfer](Levi/Transfer.lean) — Local integrability in flow box coordinates

Direct project dependencies: [Source](Levi/Source.lean), [TransverseChanges](Levi/TransverseChanges.lean)

`transfer_energy`

## [Transgression](Levi/Transgression.lean) — The differential algebra of the two transgressions

Direct project dependencies: [Forms](Levi/Forms.lean)

`d_mul` · `sd` · `dp` · `dd` · `odd_sq` · `repeat_odd` · `raw_transgression` · `curvature_closed` · `curvature_even` · `d_cs` · `d_Xi` · `q_psi` · `p_covBar` · `pq_psi` · `Psi_sq` · `twice_ddbar` · `four_form` · `combined` · `P_vertical` · `P_vertical_sq` · `cs_vertical` · `p_Psi_adapted` · `Xi_adapted` · `closed_singular` · `q_closed_singular` · `collar_expansion` · `d_one` · `d_inverse` · `closed_log` · `change_P` · `change_cs` · `change_Xi` · `change_cov` · `change_Psi` · `dz_odd` · `dzBar_odd` · `complex_area` · `complex_volume` · `swap_middle` · `coeff_mul` · `volume` · `wedge` · `form_diff` · `rank_one` · `torsion` · `AtPoint.psi` · `AtPoint.density` · `AtPoint.nonpositive` · `AtPoint.square` · `AtPoint.second_stokes` · `AtPoint.cutoff`

## [Translation](Levi/Translation.lean) — Proposition 5.2. Uniform bounds for translations along plaques

Direct project dependencies: [Transverse](Levi/Transverse.lean)

`unit_constant` (private) · `unit_average` (private) · `segment_estimate` · `translate_average` (private) · `difference_quotient_L2` · `test_bound` · `derivative_energy_of_translations` · `plaqueDiff_limit` · `continuous_plaqueDiff` · `fixed_step` · `plaque_energy`

## [Transverse](Levi/Transverse.lean) — Part V, pp. 3–8. Transverse estimates on the complement of a closed set

`localization` · `overlap_log` · `weighted_zero` (private) · `glued_ratio` · `kappa_pos` · `kappa_le_one` · `tangent` (private) · `secant_bounds` · `linearization` · `reaction_coercivity` · `young` (private) · `finite_energy_of_limit` · `finite_energy_of_test` · `energy_nonneg` · `scalar_absorption` · `exhaustion_energy` · `overlap_absorption` · `overlap_tendsto` (private) · `overlap_energy` · `infinite_area` · `difference_potential` · `derivative_aux` (private) · `derivative_absorption` · `derivative_energy` · `envelope_integrable` · `weighted_square` (private) · `reaction_sq` (private) · `gap_bound` · `forcing_integrable`

## [TransverseChanges](Levi/TransverseChanges.lean) — Deleting the transverse trace commutes with recentering

Direct project dependencies: [ManuscriptA](Levi/ManuscriptA.lean), [OverlapGradient](Levi/OverlapGradient.lean), [DensityContinuous](Levi/DensityContinuous.lean)

`offTrace_iff` · `offTrace_tendsto` · `offTrace_bounded` · `offTrace_density_top` · `one_side` (private) · `transition_exists` · `to_target` · `to_source` · `log_limit`

## [TransverseSection](Levi/TransverseSection.lean) — Transverse projections with at most one exceptional irreducible curve

Direct project dependencies: [SmoothSection](Levi/SmoothSection.lean), [RealAlgebraic](Levi/RealAlgebraic.lean)

`core_of_projection_failure` · `SmoothLeviFlat.common_factor_of_cores` · `SmoothLeviFlat.projects_of_coprime` · `SmoothLeviFlat.projection_exception_unique`

## [TransverseTheorem](Levi/TransverseTheorem.lean) — The actual transverse domains in the manuscript

Direct project dependencies: [Uniformization](Levi/Uniformization.lean), [ManuscriptGluing](Levi/ManuscriptGluing.lean)

`disk_lifting` · `curvature_3_2` · `lemma_3_2` · `Presents.glued_reference`

## [Truncate](Levi/Truncate.lean) — Smooth truncation and derivatives on the zero level in Lemma 3.2

`glue_mono` (private) · `transition_mono` (private) · `transition_deriv` (private) · `cutTest_smooth` · `cutTest_zero` · `cutTest_deriv` (private) · `cutTest_deriv_nonneg` · `cutTest_sq` · `cutTest_sign` · `cutTest_exact` · `ae_direction_zero` (private) · `ae_deriv_zero`

## [Tube](Levi/Tube.lean) — From uniform Taylor remainders to an analytic tube

`HasExpansion.sub` · `Flat.reflected_decay` · `Flat.vanish` · `HasExpansion.unique` · `HasExpansion.shift` · `HasExpansion.eq_of_exp_eq` · `HasExpansion.periodic` · `log_in_half_plane` · `HasExpansion.descend_exp` · `HasExpansion.descend_deriv` · `HasExpansion.descend_diff` · `HasExpansion.factor` · `common_chart` · `linear_centralizer` · `equal_on_fiber` · `halfspace_chart` · `PlaqueData.tube`

## [TypicalPlaque](Levi/TypicalPlaque.lean) — Homogeneous uniqueness on a single lifted plaque

Direct project dependencies: [Consequences](Levi/Consequences.lean)

`SmoothLeviFlat.typical_plaque_at` · `SmoothLeviFlat.typical_plaque` · `Presents.typical_plaque_at` · `Presents.typical_plaque`

## [Uniformization](Levi/Uniformization.lean) — Uniformizing an open subset of the unit disk in the lifting formulation

Direct project dependencies: [DiskMinimizer](Levi/DiskMinimizer.lean), [DiskBlaschke](Levi/DiskBlaschke.lean)

`uniformizedAt_of_subset_disk`

## [Uniqueness](Levi/Uniqueness.lean) — Consequences of projective intersection

Direct project dependencies: [ClosestPair](Levi/ClosestPair.lean), [Smooth](Levi/Smooth.lean)

`RetainsDiscs.inter` · `common_point` · `HasDiscs.open_part` · `HasDiscs.connected` · `SmoothLeviFlat.connected` · `SmoothLeviFlat.intersects` · `LiftedBoxes.exceptional_subset` · `LiftedBoxes.exceptional_unique` · `LiftedBoxes.exists_unique_exceptional` · `LiftedBoxes.exceptional_or_singular` · `LiftedBoxes.regular_connected`

## [WeightComparison](Levi/WeightComparison.lean) — Uniform comparison of the two weights in §§3–5

Direct project dependencies: [GlobalWeight](Levi/GlobalWeight.lean)

`compact_ratio_bound` (private) · `continuous_offset` · `uniform_comparison`
