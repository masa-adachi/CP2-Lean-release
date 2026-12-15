import Levi.FSBarriers

/-!
# Continuous truncations of coefficients on the complement

The masks vanish on a neighborhood of the deleted set. Off that set,
each point has a fixed neighborhood where the entire tail is one.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Metric
open scoped Manifold

def Mask (K : Set P) (χ : P → ℝ) : Prop :=
  Continuous χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 0

variable {K : Set P} {χ f : P → ℝ}

theorem Mask.zero (h : Mask K χ) {x : P} (hx : x ∈ K) : χ x = 0 :=
  h.2.2.self_of_nhdsSet x hx

/-- The value assigned to the coefficient on the deleted set is immaterial. -/
theorem Mask.mul (h : Mask K χ) (hf : ContinuousOn f Kᶜ) :
    Continuous (fun x => χ x * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ K
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [eventually_nhdsSet_iff_forall.mp h.2.2 x hx] with y hy
    simp only [hy,zero_mul]
  · apply (continuousWithinAt_univ _ _).mp
    rw [← union_compl_self K]
    refine ContinuousWithinAt.union ?_ (h.1.continuousWithinAt.mul (hf x hx))
    exact (h.1.continuousWithinAt.mul (continuousWithinAt_const (b := f x))).congr
      (fun y hy => by simp [h.zero hy]) rfl

theorem masks (hc : IsClosed K) :
    ∃ χ : ℕ → P → ℝ, (∀ n, Mask K (χ n)) ∧
      ∀ x ∈ Kᶜ, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, χ n y = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · refine ⟨fun _ _ => 1,fun _ => ⟨continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,?_⟩,
      fun _ _ => ⟨univ,univ_mem,Eventually.of_forall fun _ _ _ => rfl⟩⟩
    simp
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let T (n : ℕ) := {x : P | r n ≤ infDist x K}
  have ht (n : ℕ) : IsClosed (T n) := isClosed_le continuous_const (continuous_infDist_pt K)
  have hd (n : ℕ) : Disjoint K (T n) := by
    refine disjoint_left.mpr fun x hx h => ?_
    have hr : 0 < r n := by unfold r; positivity
    exact (hr.trans_le h).ne (infDist_zero_of_mem hx).symm
  choose θ hz ho hb using fun n =>
    exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ × ℂ) hc (ht n) (hd n)
  refine ⟨fun n => θ n,fun n => ⟨(θ n).contMDiff.continuous,hb n,hz n⟩,?_⟩
  intro x hx
  have hx' := (hc.not_mem_iff_infDist_pos hn).mp hx
  let a := infDist x K / 2
  have ha : a < infDist x K := half_lt_self hx'
  refine ⟨{y | a < infDist y K},(continuous_infDist_pt K).continuousAt.preimage_mem_nhds
    (lt_mem_nhds ha),?_⟩
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hr.eventually (ge_mem_nhds (half_pos hx'))] with n hn' y hy
  exact (ho n).self_of_nhdsSet y (hn'.trans (show a < infDist y K from hy).le)

end Levi.CP2.ConeMetric
