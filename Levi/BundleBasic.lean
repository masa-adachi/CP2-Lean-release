import Levi.BundleCombine
import Levi.BundleWedge

/-!
# Basic forms on the punctured cone

A rescaling depending on the base point introduces a radial term in the
derivative of a section. A basic form kills this term. Applying this to
two affine representatives gives equality of their pulled-back forms,
hence compatibility of the exterior derivatives on the overlap.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

theorem combine_basic {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {K : Set P}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (h : Presents F B) (A : BoxPartition B K j χ) {q : I → PlanePair → ℝ}
    (hs : ∀ i x, x ∈ (B.e i).source → ContDiffAt ℝ ∞ (q i) (B.e i x)) :
    Basic (combine B j χ q) :=
  ⟨combine_smooth_off h A (fun i x hi _ => hs i x hi), combine_equivariant_on h A q,
    fun _ hv c => combine_radial h A q hv c⟩

variable {a : One Vec}

theorem Basic.smul (ha : Basic a) {f : P → ℝ}
    (hf : ∀ v : Vec, v ≠ 0 → ContDiffAt ℝ ∞ (f ∘ point) v) :
    Basic (fun v => f (point v) • a v) := by
  refine ⟨fun v hv hx => (hf v hv).smul (ha.1 v hv hx), ?_, ?_⟩
  · intro v hv hx c hc w
    simp only [ContinuousLinearMap.smul_apply,point_scale hv hc,ha.2.1 v hv hx c hc w]
  · intro v hv c
    simp only [ContinuousLinearMap.smul_apply,ha.2.2 v hv c,smul_zero]

theorem Basic.pull_rescale (ha : Basic a) {s : PlanePair → Vec} {g : PlanePair → ℂ}
    {z : PlanePair} (hs : DifferentiableAt ℝ s z) (hg : DifferentiableAt ℝ g z)
    (hsv : s z ≠ 0) (hgv : g z ≠ 0) :
    pull (fun y => g y • s y) a z = pull s a z := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [pull,ContinuousLinearMap.comp_apply,fderiv_smul hg hs,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add]
  have hr : a (g z • s z) (fderiv ℝ g z w • s z) = 0 := by
    have h := ha.2.2 _ (smul_ne_zero hgv hsv) (fderiv ℝ g z w / g z)
    rwa [← mul_smul,div_mul_cancel₀ _ hgv] at h
  rw [hr,add_zero,ha.2.1 _ hsv (by simp) _ hgv]

theorem rep_rotate_scale (i : Fin 3) {z : PlanePair} (hz : z.1 ≠ 0) :
    z.1 • rep (i+1) (rotateCoord z) = rep i z := by
  funext k
  have h : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  have h1 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := by decide
  have h2 : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  rw [Pi.smul_apply,smul_eq_mul]
  rcases h i k with hki|rfl|rfl
  · subst k
    rw [rep_self,show rep (i+1) (rotateCoord z) i = (rotateCoord z).2 by
      simpa only [h2] using rep_second (i+1) (rotateCoord z)]
    exact mul_div_cancel₀ _ hz
  · rw [rep_first,rep_self,mul_one]
  · rw [rep_second,show rep (i+1) (rotateCoord z) (i+2) = (rotateCoord z).1 by
      simpa only [h1] using rep_first (i+1) (rotateCoord z)]
    exact mul_div_cancel₀ _ hz

theorem Basic.chartForm_rotate (ha : Basic a) (i : Fin 3) {z : PlanePair} (hz : z.1 ≠ 0) :
    chartForm a i z = pull rotateCoord (chartForm a (i+1)) z := by
  let s := rep (i+1) ∘ rotateCoord
  have hrot := (rotate_diff z hz).restrictScalars ℝ
  have hd := (rep_analytic (i+1) (rotateCoord z)).differentiableAt.restrictScalars ℝ
  have hs : DifferentiableAt ℝ s z := hd.comp z hrot
  have he : (fun y : PlanePair => y.1 • s y) =ᶠ[𝓝 z] rep i := by
    filter_upwards [continuousAt_fst.eventually_ne hz] with w hw
    exact rep_rotate_scale i hw
  calc
    chartForm a i z = pull (fun y : PlanePair => y.1 • s y) a z := by
      rw [chartForm,pull,pull,he.eq_of_nhds,he.fderiv_eq]
    _ = pull s a z := ha.pull_rescale hs differentiableAt_fst (rep_ne _ _) hz
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [s,pull,chartForm,Function.comp_apply,fderiv_comp z hd hrot,
        ContinuousLinearMap.comp_apply]

theorem Basic.compatible (ha : Basic a) : Compatible a := by
  intro i z hz u v
  have he : chartForm a i =ᶠ[𝓝 z] pull rotateCoord (chartForm a (i+1)) := by
    filter_upwards [continuousAt_fst.eventually_ne hz] with w hw
    exact ha.chartForm_rotate i hw
  have hr : ContDiffAt ℂ 2 rotateCoord z :=
    (contDiffAt_snd.div contDiffAt_fst hz).prodMk (contDiffAt_const.div contDiffAt_fst hz)
  have hc : ContDiffAt ℝ ∞ (chartForm a (i+1)) (rotateCoord z) :=
    pull_smooth ((rep_analytic _ _).contDiffAt.restrict_scalars ℝ)
      (ha.1 _ (rep_ne _ _) (by simp))
  rw [dOne_germ he,dOne_pull (hr.restrict_scalars ℝ) (hc.differentiableAt (by simp))]

end Levi.CP2.Bundle
