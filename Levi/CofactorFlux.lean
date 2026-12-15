import Levi.CofactorFluxReal
import Levi.CofactorTrace
import Levi.ConeSmooth

/-!
# Divergence of the complex cofactor symbol

Combining the real fluxes in the p and i p directions cancels the
directional derivatives of the holomorphic vector field. The two
remaining first-order coefficients are the real and imaginary parts
of the drift. The drift identity for the three columns then leaves
only the second derivatives.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Levi.Transverse.Plaque
open scoped ContDiff

variable {p : Pair → Pair} {s q : Pair → ℝ} {x : Pair}

private theorem acceleration_cancel (hp : AnalyticAt ℂ p x) :
    fderiv ℝ (fun z => Complex.I • p z) x (Complex.I • p x) = -fderiv ℝ p x (p x) := by
  have h := hp.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [(h.const_smul Complex.I).fderiv, h.fderiv]
  change Complex.I • fderiv ℂ p x (Complex.I • p x) = -fderiv ℂ p x (p x)
  rw [map_smul,← mul_smul,Complex.I_mul_I,neg_smul,one_smul]

private theorem eval_drift (s : Pair → ℝ) (p : Pair → Pair) (x : Pair) (L : Cot Pair) :
    L (drift s p x • p x) =
      (fderiv ℝ s x (p x) + s x * (2 * (holoDiv p x).re)) * L (p x) +
      (fderiv ℝ s x (Complex.I • p x) + s x * (-(2 * (holoDiv p x).im))) *
        L (Complex.I • p x) := by
  have expand (b : ℂ) : b • p x = b.re • p x + b.im • (Complex.I • p x) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • p x) (Complex.re_add_im b).symm
  rw [expand (drift s p x),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp [drift,Complex.star_def]
  ring

private def columnFlux (s : Pair → ℝ) (p : Pair → Pair) (q : Pair → ℝ)
    (L : Cot Pair) (y : Pair) :=
  realFlux s p q L y + realFlux s (fun z => Complex.I • p z) q L y

private theorem columnFlux_diff (L : Cot Pair) (hs : DifferentiableAt ℝ s x)
    (hp : AnalyticAt ℂ p x) (hq : ContDiffAt ℝ ∞ q x) :
    DifferentiableAt ℝ (columnFlux s p q L) x := by
  have hd := hp.differentiableAt.restrictScalars ℝ
  exact (realFlux_diff L hs hd hq).add (realFlux_diff L hs (hd.const_smul Complex.I) hq)

private theorem div_column (hs : DifferentiableAt ℝ s x)
    (hp : AnalyticAt ℂ p x) (hq : ContDiffAt ℝ ∞ q x) :
    (∑ i, fderiv ℝ (columnFlux s p q (pairBasis.coord i).toContinuousLinearMap) x
      (pairBasis i)) =
      s x * HessC q x (p x) + fderiv ℝ q x (drift s p x • p x) := by
  have hd := hp.differentiableAt.restrictScalars ℝ
  have hi := hd.const_smul Complex.I
  have he (L : Cot Pair) : fderiv ℝ (columnFlux s p q L) x =
      fderiv ℝ (realFlux s p q L) x +
        fderiv ℝ (realFlux s (fun z => Complex.I • p z) q L) x :=
    fderiv_add (realFlux_diff L hs hd hq) (realFlux_diff L hs hi hq)
  simp only [he,ContinuousLinearMap.add_apply,Finset.sum_add_distrib]
  have h₁ := realDiv_eq hp
  have h₂ := realDiv_I_eq hp
  unfold realDiv at h₁ h₂
  rw [div_realFlux pairBasis hs hd hq, div_realFlux pairBasis hs hi hq,
    h₁,h₂,acceleration_cancel hp,map_neg,eval_drift,HessC]
  ring

private theorem symbol_eval (H : Pair → Vec) (q : Pair → ℝ) (L : Cot Pair) :
    (fun y => symbol H y (fderiv ℝ q y) L) =
      fun y => ∑ j, columnFlux (scaleW H) (cof H j) q L y := by
  funext y
  simp only [symbol, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rankC,rankOne,evPair,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul,columnFlux,realFlux]
  ring

/-- The first-order contributions cancel after summing the three columns. -/
theorem div_symbol {H : Pair → Vec} {q : Pair → ℝ} {x : Pair}
    (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) (hp : ∀ j, AnalyticAt ℂ (cof H j) x)
    (hd : ∑ j : Fin 3, drift (scaleW H) (cof H j) x • cof H j x = 0)
    (hq : ContDiffAt ℝ ∞ q x) :
    divFlux pairBasis (symbol H) q x =
      scaleW H x * ∑ j : Fin 3, HessC q x (cof H j x) := by
  have hw := (weight_smooth (H x)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (scaleW H) x :=
    ((hw.comp x (ha.differentiableAt.restrictScalars ℝ)).inv (weight_pos hn).ne').pow 2
  have he (L : Cot Pair) : fderiv ℝ (fun y => symbol H y (fderiv ℝ q y) L) x =
      ∑ j, fderiv ℝ (columnFlux (scaleW H) (cof H j) q L) x := by
    rw [symbol_eval]
    exact fderiv_sum (fun j _ => columnFlux_diff L hs (hp j) hq)
  simp only [divFlux,he,ContinuousLinearMap.sum_apply]
  rw [Finset.sum_comm]
  simp_rw [fun j => div_column hs (hp j) hq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,hd,map_zero,add_zero]

end Levi.CP2.ConeMetric
