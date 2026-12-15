import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A relatively dense set of values for cosh

For the two-puncture lower bound, it suffices to find a point of
cosh⁻¹(ℕ) within a fixed distance from each complex number.
-/
noncomputable section
namespace Levi.Transverse
open Real

private theorem real_lattice_pos {x : ℝ} (hx : 0 ≤ x) :
    ∃ t : ℝ, |x-t| ≤ 3 ∧ ∃ n : ℕ, exp t + exp (-t) = 2 * n := by
  let n := ⌈exp x⌉₊
  have h1 := one_le_exp_iff.mpr hx
  have hn : exp x ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  let d := Real.sqrt ((n:ℝ)^2-1)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : d^2 = (n:ℝ)^2-1 := Real.sq_sqrt (by nlinarith)
  have hd' : d ≤ (n:ℝ) := by nlinarith
  let a : ℝ := n + d
  have ha : exp x ≤ a := by unfold a; linarith
  have hp := (exp_pos _).trans_le ha
  have hb : a ≤ 4 * exp x := by unfold a; linarith
  refine ⟨log a,?_,n,?_⟩
  · have hl := log_le_log (exp_pos _) ha
    have hu := log_le_log hp hb
    rw [log_exp] at hl
    rw [log_mul (by norm_num) (exp_pos x).ne',log_exp] at hu
    exact abs_le.mpr (by constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
  · rw [exp_neg,exp_log hp]
    have hinv : a⁻¹ = (n:ℝ)-d := by
      apply inv_eq_of_mul_eq_one_right
      unfold a
      nlinarith
    rw [hinv]
    unfold a
    ring

private theorem real_lattice (x : ℝ) :
    ∃ t : ℝ, |x-t| ≤ 3 ∧ ∃ n : ℕ, exp t + exp (-t) = 2 * n := by
  rcases le_total 0 x with hx|hx
  · exact real_lattice_pos hx
  obtain ⟨t,ht,n,hn⟩ := real_lattice_pos (neg_nonneg.mpr hx)
  refine ⟨-t,?_,n,by rw [neg_neg,add_comm,hn]⟩
  rw [show x- -t = -(-x-t) by ring,abs_neg]
  exact ht

theorem lattice (w : ℂ) : ∃ y : ℂ, ‖w-y‖ ≤ 20 ∧ ∃ n : ℕ,
    Complex.exp y + Complex.exp (-y) = 2 * n := by
  obtain ⟨t,ht,n,hn⟩ := real_lattice w.re
  let k := ⌊w.im / (2 * π)⌋
  have hp : (0:ℝ) < 2 * π := by positivity
  have hk : (k:ℝ) * (2*π) ≤ w.im := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hk' : w.im < ((k:ℝ)+1) * (2*π) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  let y : ℂ := t + k * (2 * (π:ℂ) * Complex.I)
  refine ⟨y,?_,n,?_⟩
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have he : y.re = t := by simp [y]
    have hi : y.im = (k:ℝ) * (2 * π) := by simp [y]
    rw [Complex.sub_re,Complex.sub_im,he,hi,abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith [pi_le_four]
  · have he : Complex.exp y = Complex.exp (t:ℂ) := by
      unfold y
      rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    rw [Complex.exp_neg,he,← Complex.exp_neg,← Complex.ofReal_neg,
      ← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_add,hn]
    push_cast
    rfl

end Levi.Transverse
