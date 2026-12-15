import Levi.BundleRegular
import Levi.AffineSymbol
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Curvature square of the logarithmic reference potential

In a standard affine chart we differentiate the scalar potential along
real lines, then differentiate its complex covector and antisymmetrize.
-/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric
open scoped ContDiff ComplexConjugate

private def Q (z : PlanePair) : ℝ := 1 + ‖z.1‖^2 + ‖z.2‖^2

private theorem Q_ne (z : PlanePair) : Q z ≠ 0 := by
  unfold Q
  positivity

private def B (z v : PlanePair) : ℂ := v.1 * conj z.1 + v.2 * conj z.2

private def ray (z u : PlanePair) (t : ℝ) := z + t • u

private theorem ray_zero (z u : PlanePair) : ray z u 0 = z := by simp [ray]

private theorem ray_deriv (z u : PlanePair) : HasDerivAt (ray z u) u 0 := by
  simpa only [ray,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z

private theorem Q_deriv (z u : PlanePair) :
    HasDerivAt (fun t => Q (ray z u t)) (2 * (B z u).re) 0 := by
  have h₁ := hasFDerivAt_fst.comp_hasDerivAt 0 (ray_deriv z u)
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt 0 (ray_deriv z u)
  apply ((h₁.norm_sq.const_add 1).add h₂.norm_sq).congr_deriv
  change 2 * (u.1 * conj (ray z u 0).1).re + 2 * (u.2 * conj (ray z u 0).2).re = _
  rw [ray_zero, B, Complex.add_re, mul_add]

private theorem B_deriv (z u v : PlanePair) :
    HasDerivAt (fun t => B (ray z u t) v) (B u v) 0 := by
  have h₁ := hasFDerivAt_fst.comp_hasDerivAt 0 (ray_deriv z u)
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt 0 (ray_deriv z u)
  have D {x : ℂ} := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := x)
  exact ((D.comp_hasDerivAt 0 h₁).const_mul v.1).add ((D.comp_hasDerivAt 0 h₂).const_mul v.2)

private theorem model_diff (k : ℝ) (i : Fin 3) (z : PlanePair) :
    DifferentiableAt ℝ (model k) (rep i z) :=
  (model_smooth k (rep_ne i z)).differentiableAt (by simp)

private theorem model_rep (k : ℝ) (i : Fin 3) (z v : PlanePair) :
    fderiv ℝ (model k ∘ rep i) z v = -(k/2) * (2 * (B z v).re / Q z) := by
  have h := (model_diff k i z).comp z ((rep_analytic i z).differentiableAt.restrictScalars ℝ)
  have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_deriv z v) (ray_zero z v).symm
  have hn : Q (ray z v 0) ≠ 0 := Q_ne _
  apply hd.unique
  simp only [Function.comp_def,model,weight_rep]
  simpa only [ray_zero,Q] using ((Q_deriv z v).log hn).const_mul (-(k/2))

private theorem form_rep (k : ℝ) (i : Fin 3) (z v : PlanePair) :
    chartForm (canonical k) i z v = -(k:ℂ) * B z v / Q z := by
  have hI : B z (Complex.I • v) = Complex.I * B z v := by
    simp only [B,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [chartForm,canonical,← dc_pull (rep_analytic i z).differentiableAt (model_diff k i z),
    dc_apply,model_rep,model_rep,hI,Complex.I_mul_re]
  push_cast
  conv_rhs => rw [← Complex.re_add_im (B z v)]
  ring

private theorem form_deriv (k : ℝ) (i : Fin 3) (z u v : PlanePair) :
    fderiv ℝ (chartForm (canonical k) i) z u v =
      (-(k:ℂ) * B u v * Q z - -(k:ℂ) * B z v * (B z u + B u z)) / (Q z : ℂ)^2 := by
  have h := ((chartForm_smooth (canonical_smooth k) i).differentiable (by simp) z)
  have hd := (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_deriv z u)
    (ray_zero z u).symm).clm_apply (hasDerivAt_const (0:ℝ) v)
  have hn : (Q (ray z u 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q_ne _)
  have hb : ((2 * (B z u).re : ℝ) : ℂ) = B z u + B u z := by
    rw [← Complex.add_conj]
    congr 1
    simp only [B,map_add,map_mul,starRingEnd_self_apply]
    ring
  simp only [Function.comp_apply,form_rep,map_zero,add_zero] at hd
  apply hd.unique
  simpa only [ray_zero,hb] using
    ((B_deriv z u v).const_mul (-(k:ℂ))).div (Q_deriv z u).ofReal_comp hn

private theorem dOne_rep (k : ℝ) (i : Fin 3) (z u v : PlanePair) :
    dOne (chartForm (canonical k) i) z u v =
    (-(k:ℂ) / (Q z : ℂ)^2) *
      ((B u v - B v u) * Q z - B z v * B u z + B z u * B v z) := by
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,form_deriv]
  ring

private theorem top_rep (k : ℝ) (i : Fin 3) (z : PlanePair) :
    top (dOne (chartForm (canonical k) i) z) (dOne (chartForm (canonical k) i) z) =
      -8 * (-(k:ℂ) / (Q z : ℂ)^2)^2 * Q z := by
  have h : (Q z : ℂ) = 1 + z.1 * conj z.1 + z.2 * conj z.2 := by
    simp only [Q,Complex.ofReal_add,Complex.ofReal_one,Complex.mul_conj,Complex.sq_norm]
  simp only [top,wedge,dOne_rep,B,map_zero,map_one,Complex.conj_I,zero_mul,mul_zero,
    one_mul,mul_one,zero_add,add_zero]
  generalize -(k:ℂ) / (Q z : ℂ)^2 = C
  rw [h]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The reference square in the complex orientation, for every affine chart. -/
theorem canonical_square (k : ℝ) (i : Fin 3) (z : PlanePair) :
    topPair (chartForm (canonical k) i) (chartForm (canonical k) i) z =
      2 * (2*k)^2 * chartDensity z := by
  have hn : (Q z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q_ne z)
  have h : -8 * (-(k:ℂ) / (Q z : ℂ)^2)^2 * Q z =
      ((-(2 * (2*k)^2 * chartDensity z) : ℝ) : ℂ) := by
    change _ = ((-(2 * (2*k)^2 * ((Q z)^3)⁻¹) : ℝ) : ℂ)
    push_cast
    field_simp
    ring
  rw [topPair,top_rep,h,Complex.ofReal_re,neg_neg]

end Levi.CP2.Bundle
