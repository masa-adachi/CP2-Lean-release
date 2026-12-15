import Levi.FlatCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial pair of compactly supported test functions on ℂ³

The variable is one minus the squared Euclidean length. Its positive
region is contained in the unit ball for the product norm. The second
test is twice the derivative of the first profile.
-/

namespace Levi.CP2.ConeMetric
open Set MeasureTheory Metric
open scoped ContDiff

private theorem glue_diff (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

private theorem profile_smooth : ContDiff ℝ ∞ (fun t : ℝ => t⁻¹ ^ 2 * expNegInvGlue t) := by
  have he : (fun t : ℝ => t⁻¹ ^ 2 * expNegInvGlue t) =
      fun t => fderiv ℝ expNegInvGlue t 1 := by
    funext t
    rw [(glue_diff t).hasFDerivAt.fderiv]
    simp
  rw [he]
  exact ((expNegInvGlue.contDiff (n := ⊤)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

private theorem support_of_weight {f : Vec → ℝ} (hf : ∀ x, 1 ≤ weight x → f x = 0) :
    tsupport f ⊆ closedBall (0 : Vec) 1 := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  have h : weight x < 1 := lt_of_not_ge fun h => hx (hf x h)
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hi : ‖x j‖ ^ 2 ≤ weight x :=
    Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith only [hi,h,sq_nonneg (‖x j‖ - 1)]

theorem flat_bump : ∃ φ χ : Vec → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ ∧
    tsupport φ ⊆ closedBall (0:Vec) 1 ∧ tsupport χ ⊆ closedBall (0:Vec) 1 ∧
    (∀ x, 0 ≤ χ x) ∧ 0 < (∫ x, χ x ∂volume) ∧
    ∀ i x, along (unitA i) φ x = -(coordA i x * χ x) := by
  let R := fun x : Vec => 1 - weight x
  let φ := expNegInvGlue ∘ R
  let χ := fun x : Vec => 2 * ((R x)⁻¹ ^ 2 * expNegInvGlue (R x))
  have hw : ContDiff ℝ ∞ weight := contDiff_iff_contDiffAt.mpr weight_smooth
  have hR : ContDiff ℝ ∞ R := contDiff_const.sub hw
  have hφ : ContDiff ℝ ∞ φ := expNegInvGlue.contDiff.comp hR
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.mul (profile_smooth.comp hR)
  have hs (x : Vec) (hx : 1 ≤ weight x) : expNegInvGlue (R x) = 0 :=
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)
  have hχs : tsupport χ ⊆ closedBall (0:Vec) 1 :=
    support_of_weight fun x hx => by simp only [χ,hs x hx,mul_zero]
  have hn (x : Vec) : 0 ≤ χ x :=
    mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  refine ⟨φ, χ, hφ, hχ, support_of_weight hs, hχs, hn, ?_, ?_⟩
  · have hc : HasCompactSupport χ :=
      (isCompact_closedBall (0:Vec) 1).of_isClosed_subset (isClosed_tsupport _) hχs
    have hp : 0 < χ 0 := by
      have h : R 0 = 1 := by simp [R, weight]
      simp only [χ,h,inv_one,one_pow,one_mul]
      exact mul_pos zero_lt_two (expNegInvGlue.pos_of_pos zero_lt_one)
    exact hχ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn hp.ne'
  · intro i x
    have hd : HasFDerivAt R (-fderiv ℝ weight x) x :=
      ((hw.differentiable (by simp)) x).hasFDerivAt.const_sub 1
    have he := (glue_diff (R x)).comp_hasFDerivAt x hd
    have hu : fderiv ℝ weight x (unitA i) = 2 * coordA i x := weight_along i x
    simp only [along, φ, he.fderiv, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, hu, smul_eq_mul, χ]
    ring

end Levi.CP2.ConeMetric
