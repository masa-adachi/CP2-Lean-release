import Levi.ConeMetric

/-!
# Conformal change of the scalar Laplacian

The second derivative of a holomorphic map contributes opposite terms
in the directions 1 and i. The remaining trace changes by the squared
norm of the complex derivative. No step divides by the derivative, so
the pointwise pullback formula includes critical points.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff

private theorem complex_trace (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (w : ℂ) :
    H w w + H (Complex.I * w) (Complex.I * w) =
      ‖w‖ ^ 2 * (H 1 1 + H Complex.I Complex.I) := by
  have expand (z : ℂ) :
      H z z = H (z.re • (1 : ℂ) + z.im • Complex.I) (z.re • (1 : ℂ) + z.im • Complex.I) := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  rw [expand w,expand (Complex.I * w), Complex.I_mul_re, Complex.I_mul_im,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

private theorem second_comp {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (f z)) (hf : AnalyticAt ℂ f z) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (u ∘ f) w v) z v =
      fderiv ℝ u (f z) (v * (v * deriv (deriv f) z)) +
      fderiv ℝ (fderiv ℝ u) (f z) (v * deriv f z) (v * deriv f z) := by
  have he : (fun w => fderiv ℝ (u ∘ f) w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ u (f w) (v * deriv f w)) := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.tendsto.eventually
      ((hu.of_le (m := 1) (by norm_num)).eventually (by simp))] with w hfw huw
    exact DFunLike.congr_fun (((huw.differentiableAt le_rfl).hasFDerivAt.comp w
      (hfw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv) v
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := hd.hasFDerivAt.comp z
    (hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hg := (hf.deriv.differentiableAt.hasDerivAt.const_mul v).hasFDerivAt.restrictScalars ℝ
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun (h.clm_apply hg).fderiv v

/-- Conformal change of the flat Laplacian, including the critical locus. -/
theorem lap_comp {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (f z)) (hf : AnalyticAt ℂ f z) :
    planarLap (u ∘ f) z = ‖deriv f z‖ ^ 2 * planarLap u (f z) := by
  have h (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ u w v) (f z) v =
      fderiv ℝ (fderiv ℝ u) (f z) v v := by
    simpa using second_comp (f := id) (z := f z) hu analyticAt_id v
  unfold planarLap
  rw [second_comp hu hf, second_comp hu hf, h 1, h Complex.I,
    ← complex_trace, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  simp only [one_mul, neg_mul, map_neg]
  ring

/-- The projective pullback sums the trace over the three cone axes. -/
theorem lap_pull {t : P → ℂ} {u : ℂ → ℝ} {v : Vec}
    (hf : AnalyticAt ℂ (t ∘ point) v) (hu : ContDiffAt ℝ ∞ u (t (point v))) :
    lapAt (u ∘ t) v = transSq t v * planarLap u (t (point v)) := by
  have h (j : Fin 3) : AnalyticAt ℂ (line t v j) 0 :=
    AnalyticAt.comp (g := t ∘ point) (f := axis v j) (by simpa using hf)
      (axis_analytic v j 0)
  unfold lapAt transSq
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hu' : ContDiffAt ℝ ∞ u (line t v j 0) := by simpa using hu
  simpa only [line_zero] using lap_comp (hu'.of_le (by exact WithTop.coe_le_coe.mpr le_top)) (h j)

end Levi.CP2.ConeMetric
