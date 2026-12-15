import Levi.Transverse

/-!
# Relative asymptotics from the weighted discrepancy

Combining the lower bound for E with an upper bound on the weighted
discrepancy gives a relative error controlled by the normalized energy.
-/

namespace Levi.CP2
open Filter Topology

theorem weighted_ratio_bound {q e r g a C : ℝ} (ha : 0 < a) (he : 1 ≤ e) (hr : 0 < r)
    (hl : a * r ^ 2 ≤ e) (hb : ((q - e) / Real.sqrt (1 + e)) ^ 2 ≤ C * g) :
    (q / e - 1) ^ 2 ≤ 2 * C / a * (g / r ^ 2) := by
  have hp : 0 < e := zero_lt_one.trans_le he
  have hn := (sq_nonneg _).trans hb
  have hpos : 0 < 1 + e := by positivity
  rw [div_pow,Real.sq_sqrt hpos.le] at hb
  have hsq : (q - e)^2 ≤ 2 * (C * g) * e := calc
    _ ≤ C * g * (1 + e) := (div_le_iff₀ hpos).mp hb
    _ ≤ C * g * (e + e) := mul_le_mul_of_nonneg_left (add_le_add_right he e) hn
    _ = _ := by ring
  calc
    (q / e - 1) ^ 2 = (q - e)^2 / e^2 := by
      rw [← div_pow,sub_div,div_self hp.ne']
    _ ≤ (2 * (C * g) * e) / e^2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
    _ = (2 * (C * g)) / e := by rw [sq,mul_div_mul_right _ _ hp.ne']
    _ ≤ (2 * (C * g)) / (a * r^2) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two hn) (by positivity) hl
    _ = _ := by ring

/-- The weighted forcing estimate implies Q/E tends to one wherever
the energy bound is of smaller order than the squared density. -/
theorem forcing_ratio_limit {α : Type*} {l : Filter α} {Q E ρ g : α → ℝ} {a C : ℝ}
    (ha : 0 < a) (he : Tendsto E l atTop) (hr : Tendsto ρ l atTop)
    (hl : ∀ᶠ y in l, a * ρ y ^ 2 ≤ E y)
    (hg : Tendsto (fun y => g y / ρ y ^ 2) l (𝓝 0))
    (hb : ∀ᶠ y in l, ((Q y - E y) / Real.sqrt (1 + E y)) ^ 2 ≤ C * g y) :
    Tendsto (fun y => Q y / E y) l (𝓝 1) := by
  have hu := hg.const_mul (2 * C / a)
  rw [mul_zero] at hu
  have hsq : Tendsto (fun y => (Q y / E y - 1)^2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [he.eventually (eventually_ge_atTop 1),hr.eventually (eventually_gt_atTop 0),
      hl,hb] with y hy hy' hl' hb'
    exact weighted_ratio_bound ha hy hy' hl' hb'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hsq.sqrt

end Levi.CP2
