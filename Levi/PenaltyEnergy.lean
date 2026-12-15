import Levi.PenaltyData
import Levi.ConeGreen
import Levi.ConeRealChain

/-!
# Uniform energy estimate for smooth penalized approximations

The penalty contributes a nonnegative quadratic term. We only use
absorption on the complement where the potential weight is nonnegative.
The normalized forcing, extended by zero, gives one integrable majorant
independent of the penalty, mask and approximation tolerance.
-/
namespace Levi.CP2.ConeMetric
open Set MeasureTheory Levi.Transverse Levi.FlowBox Levi.Reference

private theorem masked_absorption {C a g E Q u R : ℝ}
    (hC : 0 < C) (ha : a ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ C)
    (hE : a = 0 ∨ 0 ≤ E)
    (hr : a * ((Q - E) / Real.sqrt (1 + E))^2 ≤ R) :
    kappa C * (a * (g^2 + (1 + E) * u^2)) ≤
      a * (g^2 + E * Real.exp (2*u) * u - Q*u) +
        (2 * kappa C * C^2 + R / (4 * kappa C)) := by
  have hk := kappa_pos C
  rcases hE with h | h
  · subst a
    rw [zero_mul] at hr
    simp only [zero_mul,mul_zero,zero_add]
    positivity
  have hm := Real.sq_sqrt (show 0 ≤ 1 + E by positivity)
  have h₁ := scalar_absorption (g := g) (f := Q - E) hC.le h hm hu
  rw [energy,scalarTest,reaction,mul_pow,hm] at h₁
  have h₂ : a * (2 * kappa C * C^2 + ((Q - E) / Real.sqrt (1 + E))^2 / (4 * kappa C)) ≤
      2 * kappa C * C^2 + R / (4 * kappa C) := by
    rw [mul_add, ← mul_div_assoc]
    exact add_le_add (mul_le_of_le_one_left (by positivity) ha.2)
      (div_le_div_of_nonneg_right hr (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.1,h₂]

private theorem penalty_point {C a g E Q u R L ε D : ℝ}
    (hC : 0 < C) (ha : a ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ C)
    (hE : a = 0 ∨ 0 ≤ E)
    (hr : a * ((Q - E) / Real.sqrt (1 + E))^2 ≤ R)
    (hL : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : |D + a * Q - a * E * Real.exp (2*u) - ((1-a)*L+ε)*u| < ε) :
    kappa C * (a * (g^2 + (1 + E) * u^2)) ≤
      (g^2 + D*u) + (C + 2 * kappa C * C^2 + R / (4 * kappa C)) := by
  have hz : 0 ≤ ((1-a)*L+ε)*u^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hL) he.le) (sq_nonneg _)
  have hdu : -C ≤ (D + a * Q - a * E * Real.exp (2*u) - ((1-a)*L+ε)*u) * u := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd.le.trans he')).trans hu
  have hg := mul_le_of_le_one_left (sq_nonneg g) ha.2
  linarith only [hg,hdu,hz,masked_absorption (g := g) hC ha hu hE hr]

/-- The weighted energy bound is uniform as the mask tends to one off K,
the penalty grows and the error decreases. -/
theorem penalty_energy {I : Type*} {B : Boxes P I} {K : Set P} (S : Initial B K)
    (hc : IsClosed K) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, ∀ {χ u : P → ℝ} {L ε : ℝ},
      Mask K χ → (∀ x, SmoothScalarAt u x) → 0 ≤ L → 0 < ε → ε ≤ 1 →
      (∀ x, |u x| ≤ C) →
      (∀ x, |lap u x + χ x * S.Q x - χ x * S.E x * Real.exp (2*u x) -
        ((1-χ x)*L+ε)*u x| < ε) →
      let e := fun x => χ x * ((grad u x)^2 + (1 + S.E x) * (u x)^2)
      Integrable e fs ∧ (∫ x, e x ∂fs) ≤ M := by
  let R := Kᶜ.indicator (fun x => ((S.Q x - S.E x) / Real.sqrt (1 + S.E x))^2)
  let H := fun x => C + 2 * kappa C * C^2 + R x / (4 * kappa C)
  have hr : Integrable R fs := (integrable_indicator_iff hc.measurableSet.compl).mpr S.forcing
  have hH : Integrable H fs := (integrable_const _).add (hr.div_const _)
  refine ⟨(∫ x, H x ∂fs) / kappa C, ?_⟩
  intro χ u L ε hχ hs hL he he' hu hd e
  have huc : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hs x).continuousAt)
  have hgc : Continuous (grad u) := continuous_iff_continuousAt.mpr (fun x => grad_cont (hs x))
  have hlc : Continuous (lap u) :=
    continuous_iff_continuousAt.mpr (fun x => (lap_smooth (hs x)).continuousAt)
  have hec : Continuous e := hχ.mul ((hgc.continuousOn.pow 2).add
    ((continuousOn_const.add S.continuous).mul (huc.continuousOn.pow 2)))
  have hei : Integrable e fs :=
    hec.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun x => lap u x * u x) fs :=
    (hlc.mul huc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg := grad_sq_integrable hs
  have hgrad : Integrable (fun x => (grad u x)^2 + lap u x * u x) fs := hg.add hl
  have hpoint (x : P) :
      kappa C * e x ≤ ((grad u x)^2 + lap u x * u x) + H x := by
    refine penalty_point hC (hχ.2.1 x) (hu x) ?_ ?_ hL he he' (hd x)
    · by_cases hx : x ∈ K
      · exact Or.inl (hχ.zero hx)
      exact Or.inr (S.nonneg x hx)
    · by_cases hx : x ∈ Kᶜ
      · rw [show R x = _ from indicator_of_mem hx _]
        exact mul_le_of_le_one_left (sq_nonneg _) (hχ.2.1 x).2
      rw [show R x = 0 from indicator_of_not_mem hx _, hχ.zero (not_not.mp hx),zero_mul]
  have h := integral_mono (hei.const_mul (kappa C)) (hgrad.add hH) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hgrad hH, integral_add hg hl, global_green hs,
    neg_add_cancel, zero_add, mul_comm] at h
  exact ⟨hei,(le_div_iff₀ (kappa_pos C)).mpr h⟩

end Levi.CP2.ConeMetric
