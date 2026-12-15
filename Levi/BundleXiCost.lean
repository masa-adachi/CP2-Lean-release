import Levi.BundleXi
import Levi.BundleEnergy

/-!
# Pointwise estimate of the combined primitive

We first extend the estimate on the six real coordinate axes to an
arbitrary pair of tangent vectors. The alternating product with the
connection correction then has the required bound.
-/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {L : Vec → ℝ} {v : Vec} {a : One Vec}

private def rightDefect (F : Form d) (L : Vec → ℝ) (v u : Vec) : Vec →ₗ[ℝ] ℂ where
  toFun := defect F L v u
  map_add' := by
    intro w z
    simp only [defect,map_add]
    ring
  map_smul' := by
    intro t w
    simp only [defect,map_smul,RingHom.id_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring

private theorem axis_bound (f : Vec →ₗ[ℝ] ℂ) {M : ℝ}
    (h : ∀ i, ‖f (eps i)‖ ≤ M ∧ ‖f (Complex.I • eps i)‖ ≤ M) (w : Vec) :
    ‖f w‖ ≤ 6 * M * ‖w‖ := by
  have hw : w = ∑ i, ((w i).re • eps i + (w i).im • (Complex.I • eps i)) := by
    have expand (c : ℂ) (u : Vec) : c • u = c.re • u + c.im • (Complex.I • u) := by
      simpa only [add_smul,mul_smul,Complex.coe_smul] using
        congrArg (fun z : ℂ => z • u) (Complex.re_add_im c).symm
    simp_rw [← expand]
    funext j
    simp [eps,Finset.sum_apply,Pi.single_apply]
  calc
    _ = ‖∑ i, ((w i).re • f (eps i) + (w i).im • f (Complex.I • eps i))‖ := by
      conv_lhs => rw [hw,map_sum]
      simp only [map_add,map_smul]
    _ ≤ ∑ _i : Fin 3, (‖w‖ * M + ‖w‖ * M) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm w i)) (h i).1
          (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm w i)) (h i).2
          (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [Fin.sum_univ_three]; ring

theorem defect_cost (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (he : ∑ i : Fin 3, ∑ j : Fin 3, (‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2) ≤ 10000 * ‖dOne a v‖^2)
    (u w : Vec) : ‖defect F L v u w‖ ≤ 3600 * ‖dOne a v‖ * ‖u‖ * ‖w‖ := by
  let M := 100 * ‖dOne a v‖
  let S (i j : Fin 3) := ‖defect F L v (eps i) (eps j)‖^2 +
    ‖defect F L v (eps i) (Complex.I • eps j)‖^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hS (i j : Fin 3) : S i j ≤ M^2 := by
    have hpos (p q : Fin 3) : 0 ≤ S p q := by unfold S; positivity
    apply (Finset.single_le_sum (f := S i) (fun t _ => hpos i t) (Finset.mem_univ j)).trans
    apply (Finset.single_le_sum (f := fun k => ∑ t, S k t)
      (fun k _ => Finset.sum_nonneg (fun t _ => hpos k t)) (Finset.mem_univ i)).trans
    apply he.trans_eq
    unfold M
    ring
  have h (i : Fin 3) (y : Vec) : ‖defect F L v (eps i) y‖ ≤ 6 * M * ‖y‖ := by
    refine axis_bound (rightDefect F L v (eps i)) (fun j => ?_) y
    constructor
    · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hS i j)) hM
    · exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hS i j)) hM
  rw [defect_skew,norm_neg]
  have hw (i : Fin 3) : ‖defect F L v w (eps i)‖ ≤ 6 * M * ‖w‖ ∧
      ‖defect F L v w (Complex.I • eps i)‖ ≤ 6 * M * ‖w‖ := by
    constructor
    · rw [defect_skew,norm_neg]; exact h i w
    · rw [defect_skew,defect_J_left F hL,norm_neg,norm_neg]
      simpa only [norm_smul,Complex.norm_I,one_mul] using h i (Complex.I • w)
  apply (axis_bound (rightDefect F L v w) hw u).trans_eq
  unfold M
  ring

theorem alt_le (A : Cov Vec) {D : Vec → Vec → ℂ} {M : ℝ}
    (h : ∀ s t, ‖D s t‖ ≤ M * ‖s‖ * ‖t‖) (p q r : Vec) :
    ‖alt (fun w => A w) D p q r‖ ≤ 3 * ‖A‖ * M * ‖p‖ * ‖q‖ * ‖r‖ := by
  have hb (u s t : Vec) :
      ‖A u * D s t‖ ≤ (‖A‖ * ‖u‖) * (M * ‖s‖ * ‖t‖) := by
    rw [norm_mul]
    exact mul_le_mul (A.le_opNorm _) (h s t) (norm_nonneg _) (by positivity)
  unfold alt
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb p q r) (hb q p r)))
    (hb r p q)).trans_eq
  ring

theorem xi_cost (F : Form d) {X : Vec → Vec → Vec → Vec → ℂ} (hL : ContDiffAt ℝ ∞ L v)
    (he : ∑ i : Fin 3, ∑ j : Fin 3, (‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2) ≤ 10000 * ‖dOne a v‖^2)
    (hx : ∀ p q r, X v p q r =
      -2 * alt (fun w => a v w) (defect F L v) p q r + cs a a v p q r)
    (p q r : Vec) :
    ‖X v p q r‖ ≤ 100000 * ‖a v‖ * ‖dOne a v‖ * ‖p‖ * ‖q‖ * ‖r‖ := by
  rw [hx]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_neg,Complex.norm_ofNat]
  have hd := alt_le (a v) (defect_cost F hL he) p q r
  have hc : ‖cs a a v p q r‖ ≤ 3 * ‖a v‖ * ‖dOne a v‖ * ‖p‖ * ‖q‖ * ‖r‖ :=
    alt_le (a v) (D := fun s t => dOne a v s t) (dOne a v).le_opNorm₂ p q r
  apply (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) hc).trans
  linarith only [show 0 ≤ ‖a v‖ * ‖dOne a v‖ * ‖p‖ * ‖q‖ * ‖r‖ by positivity]

end Levi.CP2.Bundle
