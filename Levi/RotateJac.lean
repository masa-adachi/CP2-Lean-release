import Levi.Affine
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Real Jacobian of a cyclic change of affine projective chart
-/

noncomputable section
namespace Levi.CP2

def rotateCoord (z : ℂ × ℂ) := (z.2 / z.1, (1:ℂ) / z.1)

theorem rotate_diff (z : ℂ × ℂ) (hz : z.1 ≠ 0) : DifferentiableAt ℂ rotateCoord z :=
  by
    have hn := (differentiableAt_fst (𝕜 := ℂ) (p := z)).inv hz
    unfold rotateCoord
    simpa only [div_eq_mul_inv,one_mul] using
      (differentiableAt_snd.mul hn).prodMk hn

theorem rotate_fderiv (z : ℂ × ℂ) (hz : z.1 ≠ 0) (v : ℂ × ℂ) :
    fderiv ℂ rotateCoord z v =
      ((v.2 * z.1 - z.2 * v.1) / z.1^2, -v.1 / z.1^2) := by
  have ht : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z
  have hc := (rotate_diff z hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hn : (z + (0:ℂ) • v).1 ≠ 0 := by simp [hz]
  have hf : HasDerivAt (fun t : ℂ => (z + t • v).1) v.1 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const v.1).const_add z.1)
  have hs : HasDerivAt (fun t : ℂ => (z + t • v).2) v.2 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const v.2).const_add z.2)
  have h₁ := hs.div hf hn
  have h₂ := (hasDerivAt_const (0:ℂ) (1:ℂ)).div hf hn
  simpa only [zero_smul, add_zero,zero_mul,one_mul,zero_sub] using hc.unique (h₁.prodMk h₂)

theorem rotate_det (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
    |(fderiv ℝ rotateCoord z).det| = (‖z.1‖ ^ 6)⁻¹ := by
  have h : (fderiv ℂ rotateCoord z).toLinearMap.det = (z.1^3)⁻¹ := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℂ),Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Basis.finTwoProd_zero,
      Basis.finTwoProd_one, ContinuousLinearMap.coe_coe, rotate_fderiv z hz,
      Basis.coe_finTwoProd_repr,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    ring
  rw [((rotate_diff z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  change |((fderiv ℂ rotateCoord z).toLinearMap.restrictScalars ℝ).det| = _
  rw [LinearMap.det_restrictScalars,h,Algebra.norm_complex_apply,← Complex.sq_norm,
    norm_inv,norm_pow,abs_of_nonneg (sq_nonneg _),inv_pow,← pow_mul]

end Levi.CP2
