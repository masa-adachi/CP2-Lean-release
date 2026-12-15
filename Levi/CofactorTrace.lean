import Levi.ConeCofactor

/-!
# Real divergence of holomorphic vector fields on a flow box

Tracing the derivative on the real basis associated to the two complex
coordinates gives twice the real part of its complex trace.
-/
noncomputable section
namespace Levi.CP2.ConeMetric

def pairBasis : Basis (Fin 2 ⊕ Fin 2) ℝ Pair :=
  Complex.basisOneI.prod Complex.basisOneI

def realDiv (p : Pair → Pair) (x : Pair) : ℝ :=
  ∑ i, (pairBasis.coord i).toContinuousLinearMap (fderiv ℝ p x (pairBasis i))

variable {p : Pair → Pair} {x : Pair}

theorem realDiv_eq (hp : AnalyticAt ℂ p x) : realDiv p x = 2 * (holoDiv p x).re := by
  have hd (u : Pair) : fderiv ℝ p x u = fderiv ℂ p x u := by
    rw [(hp.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have h₁ : ((Complex.I, 0) : Pair) = Complex.I • ((1, 0) : Pair) := by
    simp [Prod.smul_mk]
  have h₂ : ((0, Complex.I) : Pair) = Complex.I • ((0, 1) : Pair) := by
    simp [Prod.smul_mk]
  have hc (i : Fin 2 ⊕ Fin 2) (u : Pair) :
      (pairBasis.coord i).toContinuousLinearMap u = pairBasis.repr u i := rfl
  unfold realDiv
  simp only [hc]
  simp only [holoDiv, Fintype.sum_sum_type, Fin.sum_univ_two, pairBasis,
    LinearMap.coe_toContinuousLinearMap, Basis.coord_apply, Basis.prod_repr_inl, Basis.prod_repr_inr,
    Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.inl_apply,
    LinearMap.inr_apply, hd, h₁, h₂, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.I_mul_im, Complex.add_re]
  ring

theorem realDiv_I_eq (hp : AnalyticAt ℂ p x) :
    realDiv (fun z => Complex.I • p z) x = -(2 * (holoDiv p x).im) := by
  rw [realDiv_eq (p := fun z => Complex.I • p z) ((show AnalyticAt ℂ (fun _ : Pair => Complex.I) x from analyticAt_const).smul hp)]
  simp only [holoDiv, fderiv_const_smul hp.differentiableAt, ContinuousLinearMap.smul_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul_re, Complex.add_re, Complex.add_im]
  ring

end Levi.CP2.ConeMetric
