import Levi.ClampedApprox

/-!
# Damped semilinear equations on the whole projective plane

For a strictly positive damping coefficient, a shifted right hand side
is a strict contraction after inversion of the shift. Only uniform
approximation by smooth functions is used in this argument.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse Levi.Dirichlet
open scoped ContDiff Manifold

theorem damped_approx {q e p a b : P → ℝ} {ε : ℝ} (he : 0 < ε)
    (hq : Continuous q) (hc : Continuous e) (hp : Continuous p)
    (hne : ∀ x, 0 ≤ e x) (hnp : ∀ x, ε ≤ p x)
    (ha : ∀ x, SmoothScalarAt a x) (hb : ∀ x, SmoothScalarAt b x)
    (hab : ∀ x, a x ≤ b x)
    (hlo : ∀ x, ε ≤ lap a x + q x - e x * Real.exp (2*a x) - p x*a x)
    (hhi : ∀ x, lap b x + q x - e x * Real.exp (2*b x) - p x*b x ≤ -ε) :
    ∃ u, (∀ x, SmoothScalarAt u x) ∧ ∀ x, a x ≤ u x ∧ u x ≤ b x ∧
      |lap u x + q x - e x * Real.exp (2*u x) - p x*u x| < ε := by
  have hb' : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  obtain ⟨m,hm⟩ := isCompact_univ.bddAbove_image
    (f := fun x => p x + 2 * e x * Real.exp (2*b x))
    (hp.add ((continuous_const.mul hc).mul (continuous_const.mul hb').rexp)).continuousOn
  let k := max ε m
  let r := k - ε
  have hk : 0 < k := he.trans_le (le_max_left _ _)
  have hr : 0 ≤ r := sub_nonneg.mpr (le_max_left _ _)
  have hrk : r < k := sub_lt_self _ he
  let H (x : P) (s : ℝ) := q x + (k-p x)*s - e x * Real.exp (2*s)
  have hH (u : P → ℝ) (hu : Continuous u) : Continuous (fun x => H x (u x)) :=
    (hq.add ((continuous_const.sub hp).mul hu)).sub (hc.mul (continuous_const.mul hu).rexp)
  have hl (x : P) (s t : ℝ) (_ : a x ≤ s) (hst : s ≤ t) (ht : t ≤ b x) :
      H x s ≤ H x t ∧ H x t - H x s ≤ r * (t - s) := by
    have hbound : p x + 2 * e x * Real.exp (2*b x) ≤ k :=
      (hm (mem_image_of_mem _ (mem_univ x))).trans (le_max_right _ _)
    refine ⟨rhs_mono (hne x) (by linarith only [hbound]) hst ht,?_⟩
    have hmon := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show 2*s ≤ 2*t from by linarith only [hst])) (hne x)
    unfold H r
    linarith only [hmon,mul_le_mul_of_nonneg_right (hnp x) (sub_nonneg.mpr hst)]
  obtain ⟨u,hu,hu'⟩ := clamped_approx hk hr hrk H hH ha hb hab hl ε he
    (by intro x; unfold H; linarith only [hlo x])
    (by intro x; unfold H; linarith only [hhi x])
  refine ⟨u,hu,fun x => ⟨(hu' x).1,(hu' x).2.1,?_⟩⟩
  rw [← abs_neg,show -(lap u x + q x - e x * Real.exp (2*u x) - p x*u x) =
    -lap u x + k * u x - H x (u x) by unfold H; ring]
  exact (hu' x).2.2

end Levi.CP2.ConeMetric
