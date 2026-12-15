import Levi.EuclideanGraph
import Levi.LipschitzIntegral

/-!
# Integration by parts under an affine rescaling

The test factor localizes the product for every scale, including zero.
The factor t comes from the chain rule for the first factor.
-/

namespace Levi.CP2.ConeMetric
open MeasureTheory
open scoped ContDiff

theorem scaled_parts {g η : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (he : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (x : Vec) (t : ℝ) (v : Vec) :
    t * (∫ y, along v g (x + t • y) * η y ∂volume) =
      -(∫ y, g (x + t • y) * along v η y ∂volume) := by
  let A := fun y : Vec => x + t • y
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hga : ContDiff ℝ ∞ (g ∘ A) := hg.comp hA
  have hgc : Continuous (along v g) :=
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hec : Continuous (along v η) :=
    ((he.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have h₁ : Integrable (fun y => along v g (A y) * η y) volume :=
    ((hgc.comp hA.continuous).mul he.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h₂ : Integrable (fun y => g (A y) * along v η y) volume :=
    (hga.continuous.mul hec).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have hd (y : Vec) : fderiv ℝ (fun z => (g ∘ A) z * η z) y v =
      t * (along v g (A y) * η y) + g (A y) * along v η y := by
    have ha : HasFDerivAt A (t • ContinuousLinearMap.id ℝ Vec) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add x
    have h₃ := ((hg.differentiable (by simp)) (A y)).hasFDerivAt.comp y ha
    rw [fderiv_mul h₃.differentiableAt ((he.differentiable (by simp)) y), h₃.fderiv]
    simp only [Function.comp_apply, along, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
    ring
  have hp : ContDiff ℝ 1 (fun z => (g ∘ A) z * η z) := (hga.mul he).of_le (by simp)
  have hz := (integral_lip_direction volume hp.locallyLipschitz hc.mul_left v).2
  have h₁' : Integrable (fun y => t * (along v g (A y) * η y)) volume := h₁.const_mul t
  simp_rw [hd] at hz
  rw [integral_add h₁' h₂, integral_const_mul] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Levi.CP2.ConeMetric
