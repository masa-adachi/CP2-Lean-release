import Levi.BundleEnergy

/-!
# A pointwise upper bound for the absolute curvature density

The torsion is a wedge with the defining form. Each coordinate pair
contributes at most twice the sum of the two squared coefficients times
the squared operator norm of the other covector.
-/

noncomputable section
namespace Levi.CP2.Bundle
open scoped ContDiff

variable {d : ℕ} {L : Vec → ℝ} {v : Vec}

theorem torsion_cost (F : Form d) {a : One Vec}
    (htor : ∀ u w, torsion F L v u w = a v u * beta F v w - a v w * beta F v u) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖torsion F L v (eps i) (eps j)‖^2 ≤
      12 * ‖a v‖^2 * weight (F.A v) := by
  have h (i : Fin 3) : ‖a v (eps i)‖ ≤ ‖a v‖ := by
    simpa only [norm_eps,mul_one] using (a v).le_opNorm (eps i)
  have hij (i j : Fin 3) :
      ‖torsion F L v (eps i) (eps j)‖^2 ≤
        2 * ‖a v‖^2 * (‖F.A v i‖^2 + ‖F.A v j‖^2) := by
    have hb : ‖torsion F L v (eps i) (eps j)‖ ≤
        ‖a v‖ * ‖F.A v j‖ + ‖a v‖ * ‖F.A v i‖ := by
      rw [htor,beta_eps,beta_eps]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _))
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    nlinarith only [sq_nonneg (‖a v‖ * ‖F.A v i‖ - ‖a v‖ * ‖F.A v j‖)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hij i j))).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,weight]
  push_cast
  exact le_of_eq (by ring)

theorem cost_control (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ht : traceDef (defect F L v) = 0) {a : One Vec}
    (he : ∑ i : Fin 3, ∑ j : Fin 3, (‖defect F L v (eps i) (eps j)‖^2 +
      ‖defect F L v (eps i) (Complex.I • eps j)‖^2) ≤ 10000 * ‖dOne a v‖ ^ 2)
    (htor : ∀ u w, torsion F L v u w = a v u * beta F v w - a v w * beta F v u) :
    |densityAt F L v| ≤ 10000 * ((weight v * ‖dOne a v‖)^2 +
      (weight v * (Real.exp (2 * L v) * weight (F.A v))) *
        (Real.sqrt (weight v) * ‖a v‖)^2) := by
  have hw (w : Vec) : 0 ≤ weight w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [abs_of_nonpos (densityAt_nonpos hL ht),densityAt]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,planeSquare_sum F hL ht,mul_pow,Real.sq_sqrt (hw v)]
  have hA := hw (F.A v)
  have hc : 0 ≤ weight v ^ 2 * Real.exp (2 * L v) := by positivity
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (weight v)),
    mul_le_mul_of_nonneg_left (torsion_cost F htor) hc,
    mul_nonneg (mul_nonneg hc hA) (sq_nonneg ‖a v‖)]

end Levi.CP2.Bundle
