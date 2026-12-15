import Levi.BundleDefs
import Levi.BundlePull

/-!
# Descent of the averaged plaque differential

A finite weighted sum of the pullbacks is defined on the punctured cone.
It annihilates the radial complex line and is invariant as a covector
under complex scaling. The averaging is smooth everywhere off K since
all inactive weights vanish in a neighborhood.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold
variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {K : Set P}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {v : Vec} {i : I} {c : ℂ}

theorem point_scale (hv : v ≠ 0) (hc : c ≠ 0) : point (c • v) = point v :=
  point_smul hv hc

theorem box_scale (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hc : c ≠ 0) (w : Vec) :
    fderiv ℝ (box B i) (c • v) (c • w) = fderiv ℝ (box B i) v w := by
  let L := c • ContinuousLinearMap.id ℝ Vec
  have ha : DifferentiableAt ℝ (box B i) (L v) :=
    (analytic_box h (smul_ne_zero hc hv) (i := i) (by rwa [point_scale hv hc])).differentiableAt.restrictScalars ℝ
  have he : (box B i) ∘ L =ᶠ[𝓝 v] box B i := by
    filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with y hy
    exact congrArg (B.e i) (point_scale (v := y) hy hc)
  exact DFunLike.congr_fun ((ha.hasFDerivAt.comp v L.hasFDerivAt).fderiv.symm.trans
    he.fderiv_eq) w

theorem box_radial (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (c : ℂ) : fderiv ℝ (box B i) v (c • v) = 0 := by
  have hd : DifferentiableAt ℂ (box B i) v := (analytic_box h hv hi).differentiableAt
  have hs : HasDerivAt (fun z : ℂ => z • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℂ)).smul_const v
  have he : box B i ∘ (fun z : ℂ => z • v) =ᶠ[𝓝 1] fun _ => box B i v := by
    filter_upwards [continuousAt_id.eventually_ne (show id (1 : ℂ) ≠ 0 from one_ne_zero)]
      with z hz
    exact congrArg (B.e i) (point_scale (c := z) hv hz)
  have hz := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hs (one_smul ℂ _).symm).unique
    ((hasDerivAt_const (1 : ℂ) (box B i v)).congr_of_eventuallyEq he)
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ (box B i) v (c • v) = 0
  rw [map_smul,hz,smul_zero]

theorem eta_smooth_infty {q : PlanePair → ℝ} {z : PlanePair} (hq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (eta q 0) z := by
  let F := ContinuousLinearMap.fst ℝ ℂ ℂ
  let H := (-Complex.I) • F
  have he : eta q 0 = plaqueLift q (fun _ => F) (fun _ => H) := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    simp only [eta,Pi.zero_apply,zero_smul,add_zero,plaqueLift,F,H,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Complex.real_smul,smul_eq_mul]
    ring
  rw [he]
  have hd (w : PlanePair) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ q y w) z :=
    (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((hd _).smul contDiffAt_const).add ((hd _).smul contDiffAt_const)

theorem combine_equivariant_on {S : Set P} (h : Presents F B) (A : BoxPartition B K j χ)
    (q : I → PlanePair → ℝ) : Equivariant S (combine B j χ q) := by
  intro v hv _ c hc w
  simp only [combine,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,point_scale hv hc]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : χ l (point v) = 0
  · simp [hl]
  have hi := A.sub l (subset_tsupport _ (Function.mem_support.mpr hl))
  have hbl : box B (j l) (c • v) = box B (j l) v := congrArg (B.e _) (point_scale hv hc)
  simp only [pull,ContinuousLinearMap.comp_apply,hbl,box_scale h hv hi hc]

theorem combine_equivariant (h : Presents F B) (A : BoxPartition B K j χ)
    (q : I → PlanePair → ℝ) : Equivariant K (combine B j χ q) :=
  combine_equivariant_on h A q

theorem combine_radial (h : Presents F B) (A : BoxPartition B K j χ)
    (q : I → PlanePair → ℝ) {v : Vec} (hv : v ≠ 0) (c : ℂ) :
    combine B j χ q v (c • v) = 0 := by
  simp only [combine,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : χ l (point v) = 0
  · simp [hl]
  have hi := A.sub l (subset_tsupport _ (Function.mem_support.mpr hl))
  simp only [pull,ContinuousLinearMap.comp_apply,box_radial h hv hi,map_zero,smul_zero]

theorem combine_smooth_off {S : Set P} (h : Presents F B) (A : BoxPartition B K j χ)
    {q : I → PlanePair → ℝ}
    (hs : ∀ i x, x ∈ (B.e i).source → x ∈ Sᶜ → ContDiffAt ℝ ∞ (q i) (B.e i x)) :
    SmoothOff S (combine B j χ q) := by
  intro v hv hx
  refine ContDiffAt.sum (f := fun l w => χ l (point w) •
    pull (box B (j l)) (eta (q (j l)) 0) w) ?_
  intro l _
  by_cases hl : point v ∈ tsupport (χ l)
  · have hi := A.sub l hl
    have hc := smooth_lift (f := χ l) hv (A.smooth l _)
    exact hc.smul (pull_smooth ((analytic_box h hv hi).contDiffAt.restrict_scalars ℝ)
      (eta_smooth_infty (hs _ _ hi hx)))
  · apply (contDiffAt_const (c := (0 : Cov Vec))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_point hv).eventually (not_mem_tsupport_iff_eventuallyEq.mp hl)]
      with w hw
    rw [show χ l (point w) = 0 from hw]
    exact zero_smul ℝ (pull (box B (j l)) (eta (q (j l)) 0) w)

theorem combine_smooth (h : Presents F B) (A : BoxPartition B K j χ)
    {q : I → PlanePair → ℝ}
    (hs : ∀ i x, x ∈ (B.e i).source → x ∈ Kᶜ → ContDiffAt ℝ ∞ (q i) (B.e i x)) :
    SmoothOff K (combine B j χ q) :=
  combine_smooth_off h A hs

end Levi.CP2.Bundle
