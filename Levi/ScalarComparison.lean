import Levi.LogProfile

/-!
# Comparing the logarithmic scales of two distances

The ambient distance and the transverse distance need only satisfy a one-sided
comparison. The estimate uses no smoothness of the deleted set.
-/

namespace Levi.Transverse

theorem inv_log_pos {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 2) :
    1 / (δ * Real.log (8/δ)) > 0 := by
  have hl : 1 < 8 / δ := (lt_div_iff₀ hd).mpr (by linarith)
  exact one_div_pos.mpr (mul_pos hd (Real.log_pos hl))

theorem log_scale_bound {u r L : ℝ} (hu : 0 < u) (hr : 0 < r) (hr2 : r ≤ 2)
    (hL : 1 ≤ L) (hle : u ≤ L * r) :
    u * Real.log (8/u) ≤ L * (r * Real.log (8/r)) := by
  have hl : 1 ≤ Real.log (8 / r) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    have h' : (2:ℝ) * 2 ≤ 8 / r := (le_div_iff₀ hr).mpr (by linarith)
    refine le_trans ?_ (Real.log_le_log (by norm_num) h')
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hn := zero_le_one.trans hl
  rcases le_total r u with h | h
  · have hd := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 by norm_num) hr h
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hd) hu.le).trans
      (mul_le_mul_of_nonneg_right hle hn)
  have he : Real.log (8 / u) = Real.log (8 / r) + Real.log (r / u) := by
    rw [Real.log_div (by norm_num) hu.ne',Real.log_div (by norm_num) hr.ne',
      Real.log_div hr.ne' hu.ne']
    ring
  have hru : u * Real.log (r / u) ≤ r - u := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hu)) hu.le).trans ?_
    rw [mul_sub,mul_div_cancel₀ _ hu.ne',mul_one]
  rw [he,mul_add]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hr.le hn) hL)
  linarith only [hru,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

end Levi.Transverse
