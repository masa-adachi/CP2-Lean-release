import Levi.Reference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Fubini–Study potential and its curvature square

Calculate ∂∂̄ log(1+|z|²+|w|²) by taking actual derivatives along the
four real coordinate axes. The square for a multiple of this potential
can be used directly as the unmodified reference density.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
open Levi.Forms Levi.LocalStokes Levi.Reference

namespace Levi.FS

def axis (i : Fin 4) (x : E) (t : ℝ) : E := x + t • (Pi.single i 1 : E)

@[simp] theorem axis_zero (i : Fin 4) (x : E) : axis i x 0 = x := by
  simp [axis]

def realPartial (i : Fin 4) (u : E → ℝ) (x : E) : ℝ :=
  deriv (u ∘ axis i x) 0

def entry (i j : Fin 4) (u : E → ℝ) (x : E) : ℝ :=
  realPartial j (realPartial i u) x

/-- Wirtinger derivatives with z = x₀+i x₁ and w = x₂+i x₃.
The off-diagonal entry is ∂_z ∂_w̄. -/
def complexHessian (u : E → ℝ) (x : E) : Herm :=
  ⟨(entry 0 0 u x + entry 1 1 u x) / 4, (entry 2 2 u x + entry 3 3 u x) / 4,
   (entry 0 2 u x + entry 1 3 u x) / 4, (entry 0 3 u x - entry 1 2 u x) / 4⟩

def potential (m : ℝ) (x : E) : ℝ := m * Real.log (denominator x)

theorem axis_coordinate (i j : Fin 4) (x : E) :
    HasDerivAt (fun t => axis i x t j) (if j = i then 1 else 0) 0 := by
  simpa [axis, Pi.single_apply] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : E) j)).const_add (x j))

theorem axis_denominator (i : Fin 4) (x : E) :
    HasDerivAt (denominator ∘ axis i x) (2 * x i) 0 := by
  have h (j : Fin 4) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun t => (axis i x t j) ^ 2) (if j = i then 2 * x j else 0) 0 := by
    simpa [mul_ite] using (axis_coordinate i j x).pow 2
  simpa only [comp_def, denominator, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
    (HasDerivAt.sum h).const_add 1

theorem potential_deriv (m : ℝ) (i : Fin 4) (x : E) :
    HasDerivAt (potential m ∘ axis i x) (m * (2 * x i) / denominator x) 0 := by
  have hne : (denominator ∘ axis i x) 0 ≠ 0 := by
    rw [comp_apply, axis_zero]; exact (denominator_pos x).ne'
  simpa only [potential, comp_def, axis_zero, mul_div_assoc] using
    ((axis_denominator i x).log hne).const_mul m

theorem entry_formula (m : ℝ) (i j : Fin 4) (x : E) :
    entry i j (potential m) x =
      (m * (2 * (if i = j then 1 else 0)) * denominator x -
       m * (2 * x i) * (2 * x j)) / denominator x ^ 2 := by
  have hp : realPartial i (potential m) = fun y => m * (2 * y i) / denominator y :=
    funext fun y => (potential_deriv m i y).deriv
  have hne : (denominator ∘ axis j x) 0 ≠ 0 := by
    rw [comp_apply, axis_zero]; exact (denominator_pos x).ne'
  rw [entry, hp, realPartial]
  simpa only [comp_def, axis_zero] using
    ((((axis_coordinate j i x).const_mul 2).const_mul m).div (axis_denominator j x) hne).deriv

def multiple (m : ℝ) (H : Herm) : Herm := ⟨m * H.a, m * H.b, m * H.x, m * H.y⟩

theorem hessian (m : ℝ) (x : E) :
    complexHessian (potential m) x = multiple m (matrix x) := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  ext <;> simp only [complexHessian, entry_formula, multiple, matrix, h02, h13, h03, h12,
    if_false, if_true, div_eq_mul_inv, denominator, Fin.sum_univ_four] <;> ring

theorem hessian_one (x : E) : complexHessian (potential 1) x = matrix x := by
  rw [hessian]
  simp [multiple]

theorem curvature_square (m : ℝ) (x : E) :
    (complexHessian (potential m) x).wedge (complexHessian (potential m) x) =
      2 * m ^ 2 * rho x := by
  rw [hessian]
  calc
    _ = m ^ 2 * ((matrix x).wedge (matrix x)) := by
      simp only [Herm.wedge, multiple]
      ring
    _ = _ := by rw [matrix_square]; ring

theorem square_positive {m : ℝ} (hm : m ≠ 0) (x : E) :
    0 < (complexHessian (potential m) x).wedge (complexHessian (potential m) x) := by
  rw [curvature_square]
  exact mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) (rho_pos x)

theorem square_integral (m : ℝ) :
    (∫ x, (complexHessian (potential m) x).wedge (complexHessian (potential m) x)) =
      2 * m ^ 2 * ∫ x, rho x := by
  simp_rw [curvature_square]
  rw [integral_const_mul]


/-- The argument of the logarithm is the squared length of the
homogeneous vector [1:z:w] used to parametrize the affine chart. -/
theorem chart_weight (x : E) : CP2.weight (Reference.lift x) = denominator x := by
  simp [CP2.weight, Reference.lift, denominator, Fin.sum_univ_three,
    Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The pushforward defining `Reference.fs` is the half-square of the
curvature of the unit logarithmic potential in this normalization. -/
theorem measure_eq : fs =
    Measure.map affine (volume.withDensity fun x => ENNReal.ofReal
      ((complexHessian (potential 1) x).wedge (complexHessian (potential 1) x) / 2)) := by
  have he (x : E) :
      (complexHessian (potential 1) x).wedge (complexHessian (potential 1) x) / 2 =
        rho x := by rw [curvature_square]; ring
  simp_rw [he]
  rfl

/-- After a compactly supported coordinate transgression, the reference
integral on the complement equals the curvature integral on the affine
chart. The deleted set need not be null. -/
theorem modified_integral {K : Set CP2.P} {r : CP2.P → ℝ} {m : ℝ}
    (hm : m ≠ 0) (hK : MeasurableSet K) (hz : ∀ x ∈ K, r x = 0)
    (C : Decomposition fs (fun x => r x - 2 * m ^ 2)) :
    (∫ y, r (y : CP2.P) ∂(Applications.outside fs K)) =
      ∫ x, (complexHessian (potential m) x).wedge (complexHessian (potential m) x) := by
  have hc := mul_pos zero_lt_two (sq_pos_of_ne_zero hm)
  exact ((canonical hc hz C).integral hK).trans (square_integral m).symm

theorem modified_positive {K : Set CP2.P} {r : CP2.P → ℝ} {m : ℝ}
    (hm : m ≠ 0) (hK : MeasurableSet K) (hz : ∀ x ∈ K, r x = 0)
    (C : Decomposition fs (fun x => r x - 2 * m ^ 2)) :
    0 < ∫ y, r (y : CP2.P) ∂(Applications.outside fs K) := by
  rw [modified_integral hm hK hz C, square_integral]
  exact mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) mass_positive

end Levi.FS
