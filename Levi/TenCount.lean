import Levi.TenDefs

/-! # Simultaneously satisfying the jet count and the maximum principle estimate -/

namespace Levi.CP2.Ten

private theorem decay (m : ℕ) (hm : 0 < m) :
    3 * (1/2:ℝ)^(16*m) * 4^(2*((m+m)+m)) < 1 := by
  rw [one_div,inv_pow,mul_right_comm,← div_eq_mul_inv,div_lt_one (by positivity),
    show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  calc
    _ < 2^2 * (2:ℝ)^(2*(2*((m+m)+m))) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ (2:ℝ)^(16*m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- There are m copies of a square grid of bidegrees bounded by n.
Take N linear in the number of copies, with m large enough to dominate
the fixed number of bidisks. -/
theorem count (I : Type) [Fintype I] :
    ∃ m n N : ℕ, Fintype.card I * N ^ 2 < Fintype.card (Fin m × DiscCover.Grid n) ∧
      3 * (1/2:ℝ)^N * 4^(2*((n+n)+m)) < 1 := by
  let m := 256 * (Fintype.card I + 1)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,m,16*m,?_,decay m hm⟩
  simp only [DiscCover.Grid,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = (256 * Fintype.card I) * m^2 := by ring
    _ < m * m^2 := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by positivity)
    _ ≤ m * ((m+1)*(m+1)) := by
      rw [sq]
      exact Nat.mul_le_mul_left m (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

end Levi.CP2.Ten
