import Levi.CofactorDiv

/-!
# Cancellation of first-order terms in the cofactor formula

The derivative of the inverse squared weight has two contributions in
each cofactor direction. Its radial contribution cancels the divergence
of that cofactor. The remaining three terms sum to zero by the adjugate
identity.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open scoped RealInnerProductSpace

variable {H : Pair → Vec} {x : Pair}

private theorem scale_dir (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) (p : Pair) :
    fderiv ℝ (scaleW H) x p =
      -4 * (weight (H x))⁻¹ ^ 3 * ∑ k, ⟪H x k,fderiv ℂ H x p k⟫ := by
  let A (k : Fin 3) (y : Pair) := ‖H y k‖^2
  have dh (k : Fin 3) := ((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).hasFDerivAt.comp x
    ha.differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hd (k : Fin 3) : DifferentiableAt ℝ (A k) x := (dh k).norm_sq.differentiableAt
  have hc (k : Fin 3) : fderiv ℝ (A k) x p = 2 * ⟪H x k,fderiv ℂ H x p k⟫ := by
    have he := (dh k).norm_sq.fderiv
    change fderiv ℝ (A k) x = _ at he
    rw [he,two_mul,two_smul,ContinuousLinearMap.add_apply]
    rfl
  have hh := HasFDerivAt.sum (u := Finset.univ) (fun k _ => (hd k).hasFDerivAt)
  have he : (∑ k, fderiv ℝ (A k) x) p = 2 * ∑ k, ⟪H x k,fderiv ℂ H x p k⟫ := by
    rw [ContinuousLinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hc k
  have hi := (hasDerivAt_inv (weight_pos hn).ne').comp_hasFDerivAt x hh
  have hs := (hi.mul hi).fderiv
  simp only [Function.comp_def] at hs
  unfold scaleW
  simp only [sq]
  change fderiv ℝ (fun y => (weight (H y))⁻¹ * (weight (H y))⁻¹) x = _ at hs
  rw [hs,show (∑ i, A i x) = weight (H x) from rfl]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,he]
  ring

private theorem paired_inner (a b : ℂ) :
    (⟪a,b⟫ : ℂ) + Complex.I * (⟪a,Complex.I * b⟫ : ℂ) = a * star b := by
  change ((b * (starRingEnd ℂ) a).re : ℂ) +
    Complex.I * (((Complex.I * b) * (starRingEnd ℂ) a).re : ℂ) = _
  apply Complex.ext <;> simp [Complex.star_def] <;> ring

theorem scale_dir_complex (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) (p : Pair) :
    (fderiv ℝ (scaleW H) x p : ℂ) + Complex.I * (fderiv ℝ (scaleW H) x (Complex.I • p) : ℂ) =
      -4 * (weight (H x) : ℂ)⁻¹ ^ 3 * ∑ k, H x k * star (fderiv ℂ H x p k) := by
  rw [scale_dir ha hn,scale_dir ha hn,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_sum]
  rw [mul_left_comm Complex.I,← mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => paired_inner _ _)

private theorem paired_cramer (H : Pair → Vec) (j : Fin 3) (x : Pair) :
    ∑ k, H x k * star (fderiv ℂ H x (cof H j x) k) =
      star (delta H x) * H x j - star (minor0 H j x) * (weight (H x) : ℂ) := by
  rw [cramer]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,star_sub,star_mul,mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp [unitVec,mul_comm]
    · intro k _ hkj
      simp [unitVec,Pi.single_eq_of_ne hkj]
    · simp
  · rw [weight,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm,← Complex.mul_conj,Complex.star_def]
    ring

theorem drift_cof (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) (j : Fin 3) :
    drift (scaleW H) (cof H j) x =
      (-4 * (weight (H x) : ℂ)⁻¹ ^ 3 * star (delta H x)) * H x j := by
  rw [drift,scale_dir_complex ha hn,paired_cramer,cof_div ha j]
  simp only [scaleW,Complex.ofReal_pow,Complex.ofReal_inv,star_mul,star_neg,star_ofNat]
  have hw := weight_ne hn
  field_simp
  ring

theorem drift_cancel (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) :
    ∑ j : Fin 3, drift (scaleW H) (cof H j) x • cof H j x = 0 := by
  simp only [drift_cof ha hn,mul_smul,← Finset.smul_sum,cof_sum,smul_zero]

end Levi.CP2.ConeMetric
