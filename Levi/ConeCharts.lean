import Levi.ConeMetric

/-!
# Smooth and holomorphic lifts to the punctured cone

The arbitrary choice of representative in the metric definitions is
never differentiated. Smoothness follows from a formula valid on
every local affine section.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {v : Vec} {x : P} {f : P → ℝ} {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d}

theorem smooth_lift (hv : v ≠ 0) (hf : SmoothScalarAt f (point v)) :
    ContDiffAt ℝ ∞ (f ∘ point) v := by
  let i := (chart_cover (point v)).choose
  have hi : point v ∈ (chart i).source := (chart_cover _).choose_spec
  have hd := contMDiffAt_iff_source.mp hf
  rw [modelWithCornersSelf_coe,range_id,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at hd
  have hm : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i (point v)) := hd
  apply (hm.comp v ((chart_point hv hi).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(continuousAt_point hv).preimage_mem_nhds ((chart i).open_source.mem_nhds hi)]
    with w hw
  simp only [Function.comp_apply,(chart i).left_inv (show point w ∈ (chart i).source from hw)]

theorem analytic_t {i : I} (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    AnalyticAt ℂ (B.t i ∘ point) v := by
  obtain ⟨k,hk⟩ := chart_cover (point v)
  have ha : AnalyticAt ℂ (B.t i ∘ (chart k).symm) (chart k (point v)) :=
    analyticAt_snd.comp (h.forward_box_analytic hi hk)
  apply (ha.comp (f := chart k ∘ point) (chart_point hv hk)).congr
  filter_upwards [(continuousAt_point hv).preimage_mem_nhds ((chart k).open_source.mem_nhds hk)]
    with w hw
  simp only [Function.comp_apply,(chart k).left_inv (show point w ∈ (chart k).source from hw)]

theorem descend_smooth
    (h : ∀ w : Vec, w ≠ 0 → point w = x → ContDiffAt ℝ ∞ (f ∘ point) w) :
    SmoothScalarAt f x := by
  let i := (chart_cover x).choose
  have hi : x ∈ (chart i).source := (chart_cover x).choose_spec
  have hp (z) : point (rep i z) = (chart i).symm z := point_eq (rep_ne _ _)
  have hh := h (rep i (chart i x)) (rep_ne _ _) ((hp _).trans ((chart i).left_inv hi))
  have hs : ContDiffAt ℝ ∞ (f ∘ (chart i).symm) (chart i x) := by
    apply (hh.comp _ ((rep_analytic i _).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => congrArg f (hp z).symm)
  exact contMDiffAt_iff_source.mpr hs.contMDiffAt.contMDiffWithinAt

theorem descend_cont {Y : Type*} [TopologicalSpace Y] {g : P → Y}
    (h : ∀ w : Vec, w ≠ 0 → point w = x → ContinuousAt (g ∘ point) w) :
    ContinuousAt g x := by
  obtain ⟨i,hi⟩ := chart_cover x
  have hp (z) : point (rep i z) = (chart i).symm z := point_eq (rep_ne _ _)
  have hh := h (rep i (chart i x)) (rep_ne _ _) ((hp _).trans ((chart i).left_inv hi))
  apply (hh.comp (f := rep i ∘ chart i) ((continuous_rep i).continuousAt.comp (f := chart i) ((chart i).continuousAt hi))).congr
  filter_upwards [(chart i).open_source.mem_nhds hi] with y hy
  simp only [Function.comp_apply,hp,(chart i).left_inv hy]

theorem line_smooth (hv : v ≠ 0) (hf : SmoothScalarAt f (point v)) (j : Fin 3) :
    ContDiffAt ℝ ∞ (line f v j) 0 := by
  have hd := smooth_lift hv hf
  exact ContDiffAt.comp (f := axis v j) (g := f ∘ point) 0 (by simpa using hd : ContDiffAt ℝ ∞ (f ∘ point) (axis v j 0))
    ((axis_analytic v j 0).contDiffAt.restrict_scalars ℝ)

end Levi.CP2.ConeMetric
