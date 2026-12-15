import Levi.ConeScaling

/-!
# Independence of the gradient from the homogeneous representative

The two real components of a linear functional on a complex axis
transform by a rotation and a common scaling.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff

private theorem linear_sq (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    (L w)^2 + (L (Complex.I * w))^2 = ‖w‖^2 * ((L 1)^2 + (L Complex.I)^2) := by
  have expand (z : ℂ) : L z = z.re * L 1 + z.im * L Complex.I := by
    calc
      L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := by
        simp only [Complex.real_smul, mul_one, Complex.re_add_im]
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [expand w,expand (Complex.I * w), Complex.I_mul_re, Complex.I_mul_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

variable {v : Vec} {c : ℂ}

theorem gradSqAt_smul {f : P → ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (h : ContDiffAt ℝ ∞ (f ∘ point) v) : gradSqAt f (c • v) = gradSqAt f v := by
  unfold gradSqAt
  apply weight_sum_smul v hc
  intro j
  let g := fun z : ℂ => c⁻¹ * z
  have hd : HasDerivAt g c⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹
  have h₀ : g 0 = 0 := mul_zero _
  have hu : ContDiffAt ℝ ∞ (line f v j) (g 0) :=
    ContDiffAt.comp (f := axis v j) (g := f ∘ point) _ (by simpa [h₀] using h)
      ((axis_analytic v j _).contDiffAt.restrict_scalars ℝ)
  have he (w : ℂ) : fderiv ℝ (line f (c • v) j) 0 w =
      fderiv ℝ (line f v j) 0 (w * c⁻¹) := by
    rw [(line_smul_germ f hv hc j).fderiv_eq]
    have hh := (hu.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hd.hasFDerivAt.restrictScalars ℝ)
    have e : fderiv ℝ (line f v j ∘ g) 0 w =
        fderiv ℝ (line f v j) (g 0) (w * c⁻¹) := DFunLike.congr_fun hh.fderiv w
    rw [h₀] at e
    exact e
  unfold dirSq
  rw [he,he,one_mul,linear_sq]

theorem gradSqAt_eq (f : P → ℝ) (hv : v ≠ 0) (h : ContDiffAt ℝ ∞ (f ∘ point) v) :
    grad f (point v) = Real.sqrt (gradSqAt f v) := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [grad,he,gradSqAt_smul hv hc h]

end Levi.CP2.ConeMetric
