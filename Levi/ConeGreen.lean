import Levi.ConeMean
import Levi.ConeProduct
import Levi.ConeScaling
import Levi.ConeSmooth
import Levi.FSMean

/-!
# The global quadratic Green identity on the projective plane

The product rule and the vanishing mean of a Laplacian give the polarized
symmetric form. Taking the same test function twice gives the exact
gradient energy. We use smooth functions on the entire compact plane.
The boundary of an interior Dirichlet domain would require a separate
argument.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped Manifold ContDiff

variable {f g : P → ℝ}

theorem lap_global_smooth (hf : ∀ x, SmoothScalarAt f x) (x : P) :
    SmoothScalarAt (lap f) x := by
  apply descend_smooth
  intro v hv _
  apply (lapAt_smooth (smooth_lift hv (hf _))).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw
  exact lapAt_eq f hw ((smooth_lift hw (hf _)).of_le (WithTop.coe_le_coe.mpr le_top))

theorem lap_zero_mean (hp : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs lap)
    (hf : ∀ x, SmoothScalarAt f x) : (∫ x, lap f x ∂fs) = 0 :=
  lap_mean hp hf (lap_global_smooth hf)

private theorem global_integrable (hf : ∀ x, SmoothScalarAt f x) : Integrable f fs :=
  (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cross_formula (hf : ∀ x, SmoothScalarAt f x) (hg : ∀ x, SmoothScalarAt g x) (x : P) :
    2 * crossAt f g (liftP x) =
      lap (fun y => f y * g y) x - f x * lap g x - g x * lap f x := by
  have he := lapAt_mul (smooth_lift (liftP_ne x) (hf _)) (smooth_lift (liftP_ne x) (hg _))
  rw [point_liftP] at he
  unfold lap
  rw [he]
  ring

theorem cross_integrable (hf : ∀ x, SmoothScalarAt f x) (hg : ∀ x, SmoothScalarAt g x) :
    Integrable (fun x => crossAt f g (liftP x)) fs := by
  have hm : ∀ x, SmoothScalarAt (fun y => f y * g y) x := fun x => (hf x).mul (hg x)
  apply global_integrable
  have he : (fun x => crossAt f g (liftP x)) =
      fun x => (2:ℝ)⁻¹ * (lap (fun y => f y * g y) x - f x * lap g x - g x * lap f x) := by
    funext x
    rw [← cross_formula hf hg]
    ring
  rw [he]
  intro x
  exact contMDiffAt_const.mul (((lap_global_smooth hm x).sub
    ((hf x).mul (lap_global_smooth hg x))).sub ((hg x).mul (lap_global_smooth hf x)))

theorem polarized_green
    (hf : ∀ x, SmoothScalarAt f x) (hg : ∀ x, SmoothScalarAt g x) :
    2 * (∫ x, crossAt f g (liftP x) ∂fs) =
      -(∫ x, f x * lap g x ∂fs) - (∫ x, g x * lap f x ∂fs) := by
  have hm : ∀ x, SmoothScalarAt (fun y => f y * g y) x := fun x => (hf x).mul (hg x)
  have h₀ := global_integrable (lap_global_smooth hm)
  have h₁ : Integrable (fun x => f x * lap g x) fs :=
    global_integrable (fun x => (hf x).mul (lap_global_smooth hg x))
  have h₂ : Integrable (fun x => g x * lap f x) fs :=
    global_integrable (fun x => (hg x).mul (lap_global_smooth hf x))
  rw [← integral_const_mul]
  simp_rw [cross_formula hf hg]
  have h₃ : Integrable (fun x => lap (fun y => f y * g y) x - f x * lap g x) fs := h₀.sub h₁
  rw [integral_sub h₃ h₂, integral_sub h₀ h₁, fs_mean hm, zero_sub]

theorem grad_sq_cross (f : P → ℝ) (x : P) :
    grad f x ^ 2 = crossAt f f (liftP x) := by
  rw [grad,Real.sq_sqrt (gradSqAt_nonneg _ _)]
  simp only [crossAt,gradSqAt,dirSq,sq]

theorem grad_sq_integrable (hf : ∀ x, SmoothScalarAt f x) :
    Integrable (fun x => grad f x ^ 2) fs := by
  simp_rw [grad_sq_cross]
  exact cross_integrable hf hf

theorem global_green
    (hf : ∀ x, SmoothScalarAt f x) :
    (∫ x, grad f x ^ 2 ∂fs) = -(∫ x, lap f x * f x ∂fs) := by
  simp_rw [grad_sq_cross, show ∀ x, lap f x * f x = f x * lap f x from fun _ => mul_comm _ _]
  linarith only [polarized_green hf hf]

end Levi.CP2.ConeMetric
