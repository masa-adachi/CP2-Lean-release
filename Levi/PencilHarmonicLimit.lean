import Levi.PencilInterior
import Levi.PencilPoisson

/-!
# Extending uniform boundary approximations to the closed disk

For harmonic approximants the maximum principle controls the distance
between successive approximations on the entire closed disk. The closed
graph theorem for the planar Laplacian recovers smoothness and harmonicity
of their uniform limit in the interior.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff

/-- A bound on the difference of two harmonic functions on the circle
holds throughout the disk. -/
theorem harmonic_disk_dist_le {c : ℂ} {r M : ℝ} {u v : ℂ → ℝ}
    (hu : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0)
    (hv : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ v x ∧ planarLap v x = 0)
    (hs : ∀ x ∈ sphere c r, dist (u x) (v x) ≤ M) :
    ∀ x ∈ closedBall c r, dist (u x) (v x) ≤ M := by
  have bound (a b : ℂ → ℝ)
      (ha : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ a x ∧ planarLap a x = 0)
      (hb : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ b x ∧ planarLap b x = 0)
      (hs' : ∀ x ∈ sphere c r, dist (a x) (b x) ≤ M) :
      ∀ x ∈ ball c r, a x - b x ≤ M := by
    apply maximum_from_circle (u := fun x => a x - b x)
      (fun x hx => (ha x hx).1.sub (hb x hx).1)
    · intro x hx
      have h₁ := ha x (ball_subset_closedBall hx)
      have h₂ := hb x (ball_subset_closedBall hx)
      rw [planarLap_sub h₁.1 h₂.1,h₁.2,h₂.2,sub_zero]
    · intro x hx
      exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact hs' x hx)
  intro x hx
  rw [← ball_union_sphere] at hx
  rcases hx with hi | hsx
  · rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨bound u v hu hv hs x hi,
      bound v u hv hu (fun y hy => by rw [dist_comm]; exact hs y hy) x hi⟩
  · exact hs x hsx

/-- Uniform approximation of the circle data by entire harmonic functions
gives a continuous harmonic extension to the closed disk. -/
theorem harmonic_disk_limit {c : ℂ} {r : ℝ} {g : ℂ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ℂ → ℝ, (∀ x, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0) ∧
      ∀ x ∈ sphere c r, |u x - g x| < ε) :
    ∃ u : ℂ → ℝ, ContinuousOn u (closedBall c r) ∧ EqOn u g (sphere c r) ∧
      ∀ x ∈ ball c r, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0 := by
  choose v hv he using fun n : ℕ => h ((1/2)^n) (by positivity)
  have hd (n : ℕ) (x : ℂ) (hx : x ∈ closedBall c r) :
      dist (v n x) (v (n+1) x) ≤ (3/2) * (1/2)^n := by
    refine harmonic_disk_dist_le (fun y _ => hv n y) (fun y _ => hv (n+1) y) ?_ x hx
    intro y hy
    apply (dist_triangle_right _ _ (g y)).trans
    rw [Real.dist_eq,Real.dist_eq]
    exact (add_le_add (he n y hy).le (he (n+1) y hy).le).trans_eq (by ring)
  obtain ⟨u,hu⟩ := PlanarPoisson.converge hd
  have hc := hu.continuousOn (Eventually.of_forall fun n x _ =>
    (hv n x).1.continuousAt.continuousWithinAt)
  refine ⟨u,hc,?_,?_⟩
  · intro x hx
    refine tendsto_nhds_unique (hu.tendsto_at (sphere_subset_closedBall hx)) ?_
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (he n x hx).trans hn
  · have hl : TendstoUniformlyOn (fun n => planarLap (v n)) (fun _ => 0) atTop (ball c r) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun n x _ => by rw [(hv n x).2,dist_self]; exact hε
    exact PlanarPoisson.limit_solution isOpen_ball
      ⟨fun _ _ => contDiffAt_const,continuousOn_const⟩ (hc.mono ball_subset_closedBall)
      (fun n x _ => (hv n x).1) (hu.mono ball_subset_closedBall) hl

end Levi.ConePencil
