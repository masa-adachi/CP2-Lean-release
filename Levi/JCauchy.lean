import Levi.JNear
import Mathlib.Analysis.Complex.Liouville

/-!
# Stability from uniform control of the form alone

A circle of radius ‖u‖⁻¹ about a point of norm at most two, in direction
u, stays in the closed ball of radius three. Cauchy's estimate along the
circle controls the derivative uniformly in u.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric

private theorem derivative_bound {f : Vec → Vec} (hf : Differentiable ℂ f)
    {M : ℝ} (hb : ∀ z, ‖z‖ ≤ 3 → ‖f z‖ ≤ M)
    {v : Vec} (hv : ‖v‖ ≤ 2) : ‖fderiv ℂ f v‖ ≤ M := by
  have hm := (norm_nonneg _).trans (hb 0 (by simp))
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hpos := norm_pos_iff.mpr hu
  let w := fun t : ℂ => v + t • u
  have hw (t : ℂ) : HasDerivAt w u t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const u).const_add v
  have hd : HasDerivAt (f ∘ w) (fderiv ℂ f v u) 0 :=
    (hf v).hasFDerivAt.comp_hasDerivAt_of_eq _ (hw 0) (by simp [w])
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0)
    (C := M) (inv_pos.mpr hpos)
    (hf.comp (show Differentiable ℂ w from fun t => (hw t).differentiableAt)).diffContOnCl
  rw [← hd.deriv,← div_inv_eq_mul]
  apply he
  intro t ht
  apply hb
  apply (norm_add_le _ _).trans
  rw [norm_smul,mem_sphere_zero_iff_norm.mp ht,inv_mul_cancel₀ hpos.ne']
  linarith

def Close {d : ℕ} (F : Form d) (ε : ℝ) : Prop :=
  ∀ v : Vec, ‖v‖ ≤ 3 → ‖F.A v - (form d).A v‖ ≤ ε

theorem Close.near {d : ℕ} {F : Form d} {ε : ℝ} (h : Close F ε) : Near F ε := by
  intro v hv
  refine ⟨h v (by linarith),?_⟩
  have hd := derivative_bound (F.diff.sub (form d).diff) h hv
  rwa [fderiv_sub (F.diff v) ((form d).diff v)] at hd

open MvPolynomial

/-- The ℓ¹ norm of the coefficient difference, one homogeneous component at a time. -/
def coefficientSize {d : ℕ} (F : Form d) (i : Fin 3) : ℝ :=
  ∑ m ∈ (F.coeff i - (form d).coeff i).support, ‖coeff m (F.coeff i - (form d).coeff i)‖

private theorem unit_bound {d : ℕ} (F : Form d) (i : Fin 3) {u : Vec} (hu : ‖u‖ ≤ 1) :
    ‖F.A u i - (form d).A u i‖ ≤ coefficientSize F i := by
  rw [← F.eval_coeff i u,← (form d).eval_coeff i u,← map_sub,eval_eq']
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m _
  rw [norm_mul,norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro j _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans hu)

/-- Rescaling to the unit ball costs precisely a factor of 3^(d+1). -/
theorem close_of_coefficients {d : ℕ} {F : Form d} {ε : ℝ}
    (h : ∀ i, 3^(d+1) * coefficientSize F i ≤ ε) : Close F ε := by
  intro v hv
  let u := (3:ℂ)⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = (3:ℂ)⁻¹ • v from rfl,norm_smul,norm_inv]
    norm_num
    linarith
  have he : (3:ℂ) • u = v := smul_inv_smul₀ (by norm_num : (3:ℂ) ≠ 0) v
  have hn : 0 ≤ ε := by
    have hc : 0 ≤ coefficientSize F 0 := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact (mul_nonneg (by positivity) hc).trans (h 0)
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  rw [Pi.sub_apply,← he,F.hom,(form d).hom,← mul_sub,norm_mul,norm_pow]
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [h3]
  exact (mul_le_mul_of_nonneg_left (unit_bound F i hu) (by positivity)).trans (h i)

end Levi.CP2.Jouanolou
