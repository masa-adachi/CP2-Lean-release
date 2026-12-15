import Levi.EuclideanGraph

/-!
# Localizing the flat gradient estimate

Multiplication by a cutoff extends a smooth germ on an open ball to
a globally smooth function which agrees with it on a neighborhood of
the closed ball of half the radius. All Laplacian estimates are made
inside this smaller ball.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff Manifold

theorem flatLap_germ {f g : Vec → ℝ} {x : Vec} (he : f =ᶠ[𝓝 x] g) :
    flatLap f x = flatLap g x := by
  apply Finset.sum_congr rfl
  intro j _
  have ht : Tendsto (axis x j) (𝓝 0) (𝓝 x) := by
    simpa only [axis_zero] using (axis_analytic x j 0).continuousAt.tendsto
  exact planarLap_congr (ht.eventually he)

/-- Smoothly extend from an open set while preserving all germs on a
specified closed subset. -/
theorem flat_extend {V K : Set Vec} {f : Vec → ℝ} (ho : IsOpen V)
    (hk : IsClosed K) (hs : K ⊆ V) (hf : ∀ z ∈ V, ContDiffAt ℝ ∞ f z) :
    ∃ g : Vec → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ K, g =ᶠ[𝓝 z] f := by
  obtain ⟨χ,h₀,h₁,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ, Vec)
    ho.isClosed_compl hk (disjoint_compl_left.mono_right hs)
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun y => χ y * f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z ∈ V
    · exact hχ.contDiffAt.mul (hf z hz)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsSet_iff_forall.mp h₀ z hz] with y hy
    rw [hy,zero_mul]
  · intro z hz
    filter_upwards [eventually_nhdsSet_iff_forall.mp h₁ z hz] with y hy
    rw [hy,one_mul]

theorem gradient_of_global
    (H : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec) (f : Vec → ℝ) (M : ℝ),
      0 ≤ M → ContDiff ℝ ∞ f →
      (∀ z ∈ closedBall x r, |f z| ≤ M ∧ |flatLap f z| ≤ M) →
      ‖fderiv ℝ f x‖ ≤ C * M) : GradientBound := by
  intro r hr
  obtain ⟨C,hC,hb⟩ := H (r/2) (half_pos hr)
  refine ⟨C,hC,?_⟩
  intro x f M hM hf
  have hs : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨g,hg,he⟩ := flat_extend isOpen_ball isClosed_closedBall hs (fun z hz => (hf z hz).1)
  rw [← (he x (mem_closedBall_self (half_pos hr).le)).fderiv_eq]
  apply hb x g M hM hg
  intro z hz
  rw [(he z hz).eq_of_nhds,flatLap_germ (he z hz)]
  exact (hf z (hs hz)).2

end Levi.CP2.ConeMetric
