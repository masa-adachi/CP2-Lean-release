import Levi.BundleSign

/-!
# Coercivity for the trace-free curvature defect

On each coordinate plane, subtract the vanishing square of the perturbed
form. Young's inequality allows us to absorb the terms linear in the defect
after summing over pairs of axes. The operator norm controls the perturbation.
-/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ContDiff

variable {d : ℕ} {L : Vec → ℝ} {v : Vec}

theorem norm_eps (i : Fin 3) : ‖eps i‖ = 1 := by
  rw [eps,Pi.norm_single,norm_one]

private theorem product_error (a b : ℂ) {c d : ℂ} {M : ℝ}
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    16 * |(a*b).re - ((a-c)*(b-d)).re| ≤ ‖a‖^2 + ‖b‖^2 + 144*M^2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  rw [← Complex.sub_re,show a*b - (a-c)*(b-d) = a*d + c*b - c*d by ring]
  have hb : ‖a*d + c*b - c*d‖ ≤ ‖a‖ * M + M * ‖b‖ + M * M := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add_right (norm_add_le _ _) _).trans
    simp only [norm_mul]
    gcongr
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb)
    (by norm_num : (0:ℝ) ≤ 16)).trans
  nlinarith only [sq_nonneg (‖a‖ - 8*M),sq_nonneg (‖b‖ - 8*M)]

theorem planeSquare_error {H : Vec → Vec → ℂ} {E : Two Vec}
    {u w : Vec} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (he : planeSquare (fun a b => H a b - E a b) u w = 0) :
    -8 * planeSquare H u w ≤
      ‖H u (Complex.I • u)‖^2 + ‖H w (Complex.I • w)‖^2 +
      ‖H u w‖^2 + ‖H (Complex.I • u) (Complex.I • w)‖^2 +
      ‖H u (Complex.I • w)‖^2 + ‖H (Complex.I • u) w‖^2 + 432*‖E‖^2 := by
  have h {a b : Vec} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖E a b‖ ≤ ‖E‖ := by
    simpa only [ha,hb,mul_one] using E.le_opNorm₂ a b
  have hJu : ‖Complex.I • u‖ = 1 := by rw [norm_smul,Complex.norm_I,hu,one_mul]
  have hJw : ‖Complex.I • w‖ = 1 := by rw [norm_smul,Complex.norm_I,hw,one_mul]
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 16)).trans
    (product_error (H u (Complex.I • u)) (H w (Complex.I • w)) (h hu hJu) (h hw hJw))
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num : (0:ℝ) ≤ 16)).trans
    (product_error (H u w) (H (Complex.I • u) (Complex.I • w)) (h hu hw) (h hJu hJw))
  have h₃ := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 16)).trans
    (product_error (H u (Complex.I • w)) (H (Complex.I • u) w) (h hu hJw) (h hJu hw))
  simp only [planeSquare,Complex.add_re,Complex.sub_re] at he ⊢
  linarith only [he,h₁,h₂,h₃]

theorem planeSquare_sum (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ht : traceDef (defect F L v) = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, planeSquare (defect F L v) (eps i) (eps j) =
    -2 * ∑ i : Fin 3, ∑ j : Fin 3, (‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2) := by
  unfold traceDef at ht
  simp only [planeSquare_eq F hL,← sub_add_eq_sub_sub,← Finset.mul_sum,
    Finset.sum_sub_distrib,ht,mul_zero,zero_sub,Finset.sum_neg_distrib]
  ring

theorem energy_control (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ht : traceDef (defect F L v) = 0) {E : Two Vec}
    (he : ∀ u w, planeSquare (fun a b => defect F L v a b - E a b) u w = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2) ≤ 10000 * ‖E‖^2 := by
  let S (i j : Fin 3) := ‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2
  have hD (i : Fin 3) :
      ‖defect F L v (eps i) (Complex.I • eps i)‖^2 ≤ ∑ j, S i j := by
    apply (le_add_of_nonneg_left (sq_nonneg (‖defect F L v (eps i) (eps i)‖))).trans
    exact Finset.single_le_sum (f := S i) (fun j _ => by unfold S; positivity)
      (Finset.mem_univ i)
  have hbound (i j : Fin 3) :
      -8 * planeSquare (defect F L v) (eps i) (eps j) ≤
        (∑ k, S i k) + (∑ k, S j k) + 2 * S i j + 432*‖E‖^2 := by
    have h := planeSquare_error (H := defect F L v) (E := E)
      (norm_eps i) (norm_eps j) (he _ _)
    rw [defect_J F hL,defect_J_left F hL,norm_neg] at h
    apply h.trans
    conv_rhs => arg 1; arg 2; unfold S
    linarith only [hD i,hD j]
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound i j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.mul_sum] at hall
  rw [planeSquare_sum F hL ht] at hall
  unfold S at hall
  push_cast at hall
  linarith only [hall,sq_nonneg ‖E‖]

end Levi.CP2.Bundle
