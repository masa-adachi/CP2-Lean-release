import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product rule remainders in Lemma 3.3

Here `a` stands for the pairing of the two gradients, `b` for the
Laplacian of the weight, and `d` for the norm of the overlap gradient.
The same estimate covers an empty family of weights.
-/

namespace Levi.CP2

theorem product_remainder_bound {n : ℕ} {M ρ : ℝ} (hρ : 1 ≤ ρ)
    {a b d h : Fin n → ℝ} (ha : ∀ l, |a l| ≤ M * d l) (hb : ∀ l, |b l| ≤ M) :
    (∑ l, (2 * a l + h l * b l)) ^ 2 ≤
      (10 * n * M ^ 2) * ∑ l, (d l ^ 2 + (ρ * h l) ^ 2) := by
  have pointwise (l : Fin n) :
      (2 * a l + h l * b l) ^ 2 ≤ (10 * M ^ 2) * (d l ^ 2 + (ρ * h l) ^ 2) := by
    have ha₂ := sq_le_sq.mpr ((ha l).trans (le_abs_self _))
    have hb₂ := sq_le_sq.mpr ((hb l).trans (le_abs_self _))
    have hρ₂ : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
    have hm := mul_le_mul_of_nonneg_right hρ₂ (sq_nonneg M)
    have hh := mul_le_mul_of_nonneg_left (hb₂.trans ((one_mul _).symm.le.trans hm))
      (sq_nonneg (h l))
    linarith only [ha₂, hh, sq_nonneg (a l - 2 * (h l * b l)),
      sq_nonneg (a l), sq_nonneg (h l * b l)]
  calc
    _ ≤ (n : ℝ) * ∑ l, (2 * a l + h l * b l) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun l => 2 * a l + h l * b l)
    _ ≤ (n : ℝ) * ∑ l, (10 * M ^ 2) * (d l ^ 2 + (ρ * h l) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => pointwise l) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

end Levi.CP2
