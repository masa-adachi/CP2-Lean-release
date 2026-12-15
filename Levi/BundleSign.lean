import Levi.BundleDensity

/-!
# The pointwise sign of the curvature density

The antisymmetric part of the real Hessian cancels in the differential of
the complex covector. For the remaining imaginary (1,1)-form, a coordinate
plane contributes the determinant of a two by two Hermitian matrix. Summing
the diagonal products gives the square of the trace.
-/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {L : Vec → ℝ} {v : Vec}

theorem dOne_dc_eval (hL : ContDiffAt ℝ ∞ L v) (u w : Vec) :
    dOne (dc L) v u w = Complex.I *
      ((fderiv ℝ (fderiv ℝ L) v w (Complex.I • u) : ℂ) -
        (fderiv ℝ (fderiv ℝ L) v u (Complex.I • w) : ℂ)) := by
  have hg := ((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h (a : Vec) := Complex.ofRealCLM.hasFDerivAt.comp v
    (hg.clm_apply (hasFDerivAt_const a v))
  have he (a b : Vec) : fderiv ℝ (dc L) v a b =
      (fderiv ℝ (fderiv ℝ L) v a b : ℂ) -
        Complex.I * (fderiv ℝ (fderiv ℝ L) v a (Complex.I • b) : ℂ) := by
    have hc := ((dc_smooth hL).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const b v)
    have hd := (h b).sub ((h (Complex.I • b)).const_mul Complex.I)
    simpa using DFunLike.congr_fun (hc.unique hd) a
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,he]
  rw [hL.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) u w]
  ring

theorem defect_skew (F : Form d) (L : Vec → ℝ) (v u w : Vec) :
    defect F L v u w = -defect F L v w u := by
  simp only [defect,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
  ring

theorem defect_re_zero (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (u w : Vec) :
    (defect F L v u w).re = 0 := by
  simp [defect,dOne_dc_eval hL,div_eq_mul_inv,-Complex.ofReal_exp]
  ring

theorem defect_J (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (u w : Vec) :
    defect F L v (Complex.I • u) (Complex.I • w) = defect F L v u w := by
  have hs := hL.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  simp only [defect,dOne_dc_eval hL,← mul_smul,Complex.I_mul_I,neg_one_smul,
    map_neg,Complex.ofReal_neg,beta_smul,map_mul,Complex.conj_I,
    hs (Complex.I • w) u,hs (Complex.I • u) w]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem defect_J_left (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (u w : Vec) :
    defect F L v (Complex.I • u) w = -defect F L v u (Complex.I • w) := by
  have hn : ∀ a b, defect F L v a (-b) = -defect F L v a b := by
    intro a b
    simp only [defect,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
      map_neg,ContinuousLinearMap.neg_apply]
    ring
  rw [← defect_J F hL u (Complex.I • w),← mul_smul,Complex.I_mul_I,neg_one_smul,hn,neg_neg]

theorem planeSquare_eq (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (u w : Vec) :
    planeSquare (defect F L v) u w =
      2 * ((defect F L v u (Complex.I • u)).im * (defect F L v w (Complex.I • w)).im -
        ‖defect F L v u w‖ ^ 2 - ‖defect F L v u (Complex.I • w)‖ ^ 2) := by
  simp only [planeSquare,defect_J F hL,defect_J_left F hL,Complex.sub_re,Complex.add_re,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,defect_re_zero F hL,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem densityAt_nonpos {F : Form d} (hL : ContDiffAt ℝ ∞ L v)
    (ht : traceDef (defect F L v) = 0) : densityAt F L v ≤ 0 := by
  let a (i : Fin 3) := (defect F L v (eps i) (Complex.I • eps i)).im
  have hsum : ∑ i, a i = 0 := ht
  have he (i : Fin 3) : ∑ j, 2 * (a i * a j) = 0 := by
    rw [← Finset.mul_sum,← Finset.mul_sum,hsum,mul_zero,mul_zero]
  unfold densityAt
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply Finset.sum_nonpos
  intro i _
  rw [← he i]
  apply Finset.sum_le_sum
  intro j _
  rw [planeSquare_eq F hL]
  apply le_trans (sub_le_self _ (by positivity))
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))) (by norm_num)

end Levi.CP2.Bundle
