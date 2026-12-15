import Levi.ConeJetPullback
import Levi.ConeCharts

/-!
# Two-jet continuity for the projective metric

For each projective point, fix its homogeneous representative. After
pulling each coordinate line into the affine chart, the curve and both
of its derivatives are fixed independently of the function being tested.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse Levi.Dirichlet
open scoped ContDiff

variable {v : Vec} {i : Fin 3} {f : P → ℝ}

theorem chart_line_smooth (hv : v ≠ 0) (hi : point v ∈ (chart i).source) (j : Fin 3) :
    ContDiffAt ℝ ∞ (line (chart i) v j) 0 := by
  have h : AnalyticAt ℂ (chart i ∘ point) (axis v j 0) := by
    rw [axis_zero]
    exact chart_point hv hi
  exact (h.comp (axis_analytic v j 0)).contDiffAt.restrict_scalars ℝ

theorem line_chart_germ (hv : v ≠ 0) (hi : point v ∈ (chart i).source) (j : Fin 3) :
    line f v j =ᶠ[𝓝 0] (f ∘ (chart i).symm) ∘ line (chart i) v j := by
  have ha : Tendsto (axis v j) (𝓝 0) (𝓝 v) := by
    simpa only [axis_zero] using (axis_analytic v j 0).continuousAt.tendsto
  have hc := (continuousAt_point hv).tendsto.comp ha
  filter_upwards [hc.eventually ((chart i).open_source.eventually_mem hi)] with z hz
  exact congrArg f ((chart i).left_inv hz).symm

theorem lapAt_chart (hv : v ≠ 0) (hi : point v ∈ (chart i).source)
    (hf : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i (point v))) :
    lapAt f v = weight v * ∑ j : Fin 3, pullLap (line (chart i) v j)
      (scalarJet (f ∘ (chart i).symm) (chart i (point v))) := by
  unfold lapAt
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hu : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (line (chart i) v j 0) := by
    rwa [line_zero]
  simpa only [line_zero] using
    pullLap_eq (line_chart_germ hv hi j) (chart_line_smooth hv hi j) hu

theorem gradSqAt_chart (hv : v ≠ 0) (hi : point v ∈ (chart i).source)
    (hf : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i (point v))) :
    gradSqAt f v = weight v * ∑ j : Fin 3, pullDirSq (line (chart i) v j)
      (scalarJet (f ∘ (chart i).symm) (chart i (point v))) := by
  unfold gradSqAt
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hu : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (line (chart i) v j 0) := by
    rwa [line_zero]
  simpa only [line_zero] using
    pullDirSq_eq (line_chart_germ hv hi j) (chart_line_smooth hv hi j) hu

theorem lap_jet : JetAction lap := by
  intro x i hi
  refine ⟨fun p => weight (liftP x) * ∑ j : Fin 3, pullLap (line (chart i) (liftP x) j) p,
    continuous_const.mul (continuous_finset_sum _ (fun _ _ => continuous_pullLap _)),?_⟩
  intro f hf
  have hs : point (liftP x) ∈ (chart i).source := by rwa [point_liftP]
  have ha : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i (point (liftP x))) := by
    rwa [point_liftP]
  simpa only [point_liftP] using lapAt_chart (liftP_ne x) hs ha

theorem grad_jet : JetAction grad := by
  intro x i hi
  refine ⟨fun p => Real.sqrt (weight (liftP x) *
    ∑ j : Fin 3, pullDirSq (line (chart i) (liftP x) j) p),
    (continuous_const.mul (continuous_finset_sum _ (fun _ _ => continuous_pullDirSq _))).sqrt,?_⟩
  intro f hf
  have hs : point (liftP x) ∈ (chart i).source := by rwa [point_liftP]
  have ha : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i (point (liftP x))) := by
    rwa [point_liftP]
  simpa only [point_liftP] using congrArg Real.sqrt (gradSqAt_chart (liftP_ne x) hs ha)

end Levi.CP2.ConeMetric
