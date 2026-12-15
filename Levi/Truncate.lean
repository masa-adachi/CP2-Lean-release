import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth truncation and derivatives on the zero level in Lemma 3.2

Use the same smooth truncation for either sign of the overlap. The derivative
dominates the square of its profile, which suffices to absorb the mixed term.
For a fixed direction the exceptional zeros of a differentiable function
are isolated on each parallel line. Disintegration in two directions gives
the almost everywhere assertion used in passing to the limit.
-/

noncomputable section
namespace Levi.Transverse
open Set Filter Topology MeasureTheory
open scoped ContDiff

private theorem glue_mono : Monotone expNegInvGlue := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg _
  · have hy := lt_of_lt_of_le (not_le.mp hx) hxy
    simp only [expNegInvGlue,if_neg hx,if_neg hy.not_le,Real.exp_le_exp,neg_le_neg_iff]
    simpa only [one_div] using one_div_le_one_div_of_le (not_le.mp hx) hxy

private theorem transition_mono : Monotone Real.smoothTransition := by
  intro x y hxy
  apply (div_le_div_iff₀ (Real.smoothTransition.pos_denom x)
    (Real.smoothTransition.pos_denom y)).mpr
  rw [mul_add,mul_add,mul_comm (expNegInvGlue y) (expNegInvGlue x)]
  exact add_le_add_left (mul_le_mul (glue_mono hxy) (glue_mono (sub_le_sub_left hxy 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) _

private theorem transition_deriv (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  have ht := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) x).hasDerivAt.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact smul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr
    (transition_mono (le_add_of_nonneg_right (le_of_lt ht))))

/-- The profile is zero around zero and one when |u| > 2 ε for ε > 0. -/
def cutTest (ε u : ℝ) : ℝ := u * Real.smoothTransition (u^2/ε^2 - 1)

theorem cutTest_smooth (ε : ℝ) : ContDiff ℝ ∞ (cutTest ε) := by
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).div_const (ε^2)).sub contDiff_const))

theorem cutTest_zero {ε u : ℝ} (h : |u| ≤ ε) : cutTest ε u = 0 := by
  have hs : u^2 / ε^2 ≤ 1 := by
    rcases eq_or_ne ε 0 with he|he
    · simp [he]
    · exact (div_le_one (sq_pos_of_ne_zero he)).mpr (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [cutTest, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), mul_zero]

private theorem cutTest_deriv (ε u : ℝ) :
    Real.smoothTransition (u^2/ε^2 - 1) ≤ deriv (cutTest ε) u := by
  have ht := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) (u^2/ε^2 - 1)).hasDerivAt
  have hu := (((hasDerivAt_id' u).pow 2).div_const (ε^2)).sub_const 1
  have hd := (hasDerivAt_id' u).mul (ht.comp u hu)
  have he : deriv (cutTest ε) u = Real.smoothTransition (u^2/ε^2 - 1) +
      deriv Real.smoothTransition (u^2/ε^2 - 1) * (2*u^2/ε^2) := by
    refine hd.deriv.trans ?_
    simp only [Function.comp_apply,Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (transition_deriv _) (by positivity))

theorem cutTest_deriv_nonneg (ε u : ℝ) : 0 ≤ deriv (cutTest ε) u :=
  (Real.smoothTransition.nonneg _).trans (cutTest_deriv ε u)

theorem cutTest_sq (ε u : ℝ) : (cutTest ε u)^2 ≤ u^2 * deriv (cutTest ε) u := by
  rw [cutTest,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq]
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (cutTest_deriv ε u)

theorem cutTest_sign (ε u : ℝ) : 0 ≤ u * cutTest ε u := by
  rw [cutTest,← mul_assoc,← sq]
  exact mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)

theorem cutTest_exact {ε u : ℝ} (he : 0 < ε) (h : 2*ε < |u|) :
    cutTest ε u = u ∧ deriv (cutTest ε) u = 1 := by
  have hv : cutTest ε =ᶠ[𝓝 u] id := by
    filter_upwards [continuousAt_id.abs.eventually_const_lt h] with x hx
    have hs : (2*ε)^2 ≤ |x|^2 := pow_le_pow_left₀ (by positivity) hx.le 2
    rw [sq_abs] at hs
    have h₁ : 1 ≤ x^2 / ε^2 - 1 := by
      apply le_sub_iff_add_le.mpr
      apply (le_div_iff₀ (by positivity : 0 < ε^2)).mpr
      nlinarith [sq_nonneg ε]
    rw [cutTest,Real.smoothTransition.one_of_one_le h₁,mul_one,id]
  exact ⟨hv.eq_of_nhds,hv.deriv_eq.trans (deriv_id _)⟩

private theorem ae_direction_zero {Ω : Set ℂ} {h : ℂ → ℝ}
    (ho : IsOpen Ω) (hh : DifferentiableOn ℝ h Ω) (v : ℂ) :
    ∀ᵐ x ∂volume.restrict Ω, h x = 0 → fderiv ℝ h x v = 0 := by
  classical
  let B := {x | x ∈ Ω ∧ h x = 0 ∧ fderiv ℝ h x v ≠ 0}
  have hB : MeasurableSet B := by
    have hp := hh.continuousOn.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
      ho.measurableSet
    have he : B = Ω ∩ ((Ω.piecewise h (fun _ => (0:ℝ))) ⁻¹' {0} ∩
        (fun x => fderiv ℝ h x v) ⁻¹' ({0}ᶜ : Set ℝ)) := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [B,hx]
    rw [he]
    exact ho.measurableSet.inter ((hp (measurableSet_singleton 0)).inter
      (measurable_fderiv_apply_const ℝ h v (measurableSet_singleton 0).compl))
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  suffices he : ∀ y : ℂ, ∀ᵐ t : ℝ, y + t • v ∈ Bᶜ by
    have ht : ∀ᵐ x : ℂ, x ∈ Bᶜ :=
      ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume volume hB.compl he
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [ht] with x hx hx' hz
    exact by_contra (fun hn => hx ⟨hx',hz,hn⟩)
  intro y
  let M := {t : ℝ | y + t • v ∈ B}
  haveI : DiscreteTopology M := by
    apply discreteTopology_subtype_iff.mpr
    rintro t ⟨hx,_,hn⟩
    have hd : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    have hm := (hh.differentiableAt (ho.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt t hd
    apply inf_principal_eq_bot.mpr
    exact (hm.eventually_ne (c := 0) hn).mono fun _ he hh' => he hh'.2.1
  have hc : M.Countable :=
    Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  exact (ae_iff.mpr (show volume {t : ℝ | y + t • v ∉ Bᶜ} = 0 by
    simpa only [mem_compl_iff,not_not,M] using hc.measure_zero volume))

/-- A differentiable function has zero differential at almost every zero
in an open set. This is an assertion for Lebesgue area in the plane. -/
theorem ae_deriv_zero {Ω : Set ℂ} {h : ℂ → ℝ}
    (ho : IsOpen Ω) (hh : DifferentiableOn ℝ h Ω) :
    ∀ᵐ x ∂volume.restrict Ω, h x = 0 → fderiv ℝ h x = 0 := by
  filter_upwards [ae_direction_zero ho hh 1,ae_direction_zero ho hh Complex.I]
    with x hx hy hz
  apply ContinuousLinearMap.ext
  intro z
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im z).symm
  rw [he,map_add,map_smul,map_smul,hx hz,hy hz,smul_zero,smul_zero,zero_add]
  rfl

end Levi.Transverse
