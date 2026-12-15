import Levi.Jets
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# From a uniform majorant to a holomorphic slope on a bidisk

The complex derivative is taken on the product space. Cauchy estimates
on affine lines provide a summable majorant for the Fréchet derivatives
on every smaller ball. This also applies to functions of more variables.
-/

noncomputable section
namespace Levi.Jets
open Filter Set Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem inner_cauchy {x : E} {r M : ℝ} (hr : 0 < r) {f : E → ℂ}
    (h : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  obtain ⟨hx,hb⟩ := h x (mem_closedBall_self hr.le)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ((norm_nonneg _).trans hb) hr.le)
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hp := norm_pos_iff.mpr hu
  let w := fun t : ℂ => x + t • u
  have hw (t : ℂ) : HasDerivAt w u t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const u).const_add x
  have hw' (t : ℂ) (ht : t ∈ closedBall (0:ℂ) (r / ‖u‖)) : w t ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,show w t = x + t • u from rfl,add_sub_cancel_left,norm_smul]
    exact (le_div_iff₀ hp).mp (mem_closedBall_zero_iff.mp ht)
  have hd : HasDerivAt (f ∘ w) (fderiv ℂ f x u) 0 :=
    hx.hasFDerivAt.comp_hasDerivAt_of_eq _ (hw 0) (by simp [w])
  have hdiff : DifferentiableOn ℂ (f ∘ w) (closedBall 0 (r/‖u‖)) := by
    intro t ht
    exact ((h _ (hw' t ht)).1.comp t (hw t).differentiableAt).differentiableWithinAt
  have hc : DiffContOnCl ℂ (f ∘ w) (ball 0 (r/‖u‖)) :=
    ⟨hdiff.mono ball_subset_closedBall, hdiff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hn := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hp) hc
    (fun t ht => (h _ (hw' t (sphere_subset_closedBall ht))).2)
  rw [hd.deriv.symm]
  exact hn.trans_eq (by field_simp)

theorem holomorphic_sum {s : Set E} {f : ℕ → E → ℂ} {M : ℕ → ℝ}
    (hs : IsOpen s) (hm : Summable M)
    (h : ∀ n, ∀ z ∈ s, DifferentiableAt ℂ (f n) z ∧ ‖f n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z => ∑' n, f n z) s := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
  have hnear (y) (hy : y ∈ ball z (r/2)) : closedBall y (r/2) ⊆ s := by
    intro w hw
    apply hr'
    apply mem_closedBall.mpr
    exact (dist_triangle w y z).trans
      ((add_le_add (mem_closedBall.mp hw) (mem_ball.mp hy).le).trans_eq (add_halves r))
  have hd := hasFDerivAt_tsum_of_isPreconnected
    (f := f) (f' := fun n y => fderiv ℂ (f n) y)
    (hm.div_const (r/2)) isOpen_ball (convex_ball z (r/2)).isPreconnected
    (fun n y hy => (h n y (hnear y hy (mem_closedBall_self (half_pos hr).le))).1.hasFDerivAt)
    (fun n y hy => inner_cauchy (half_pos hr) (fun w hw => h n w (hnear y hy hw)))
    (mem_ball_self (half_pos hr)) (Summable.of_norm_bounded _ hm (fun n => (h n z hz).2))
    (mem_ball_self (half_pos hr))
  exact hd.differentiableAt.differentiableWithinAt

def slopeSum (g : ℕ → ℂ → ℂ) (p : ℂ × ℂ) : ℂ := ∑' n, g n p.1 * p.2 ^ n

theorem slopeSum_holomorphic {g : ℕ → ℂ → ℂ} {R r B : ℝ} (hr : 0 < r)
    (hh : ∀ n, ∀ z ∈ ball (0:ℂ) R, DifferentiableAt ℂ (g n) z)
    (hb : ∀ n, ∀ z ∈ ball (0:ℂ) R, ‖g n z‖ * r^n ≤ B) :
    DifferentiableOn ℂ (slopeSum g) (ball (0:ℂ) R ×ˢ ball (0:ℂ) r) := by
  intro p hp
  obtain ⟨s,hs,hlt⟩ := exists_between (mem_ball_zero_iff.mp hp.2)
  let U := ball (0:ℂ) R ×ˢ ball (0:ℂ) s
  have hu : IsOpen U := isOpen_ball.prod isOpen_ball
  have hm := (summable_geometric_of_lt_one
    (div_nonneg ((norm_nonneg _).trans hs.le) hr.le) ((div_lt_one hr).mpr hlt)).mul_left B
  have h : DifferentiableOn ℂ (slopeSum g) U := by
    apply holomorphic_sum (f := fun n (z : ℂ × ℂ) => g n z.1 * z.2^n) hu hm
    intro n z hz
    refine ⟨((hh n z.1 hz.1).comp z differentiableAt_fst).mul (differentiableAt_snd.pow n),?_⟩
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖g n z.1‖ * s ^ n := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (mem_ball_zero_iff.mp hz.2).le n) (norm_nonneg _)
      _ = ‖g n z.1‖ * r ^ n * (s/r) ^ n := by rw [mul_assoc, ← mul_pow,mul_div_cancel₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb n z.1 hz.1) (pow_nonneg (div_nonneg ((norm_nonneg _).trans hs.le) hr.le) n)
  have hp' : p ∈ U := ⟨hp.1,mem_ball_zero_iff.mpr hs⟩
  exact (h.differentiableAt (hu.mem_nhds hp')).differentiableWithinAt

end Levi.Jets
