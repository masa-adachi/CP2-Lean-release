import Levi.ScalarComparison
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Support

/-!
# A family of cutoffs from the distance to a closed set

Only the metric and a bound on the distance to the deleted set are
needed. This avoids choosing base points and numbering components.
-/
noncomputable section
namespace Levi.Transverse
open Set Filter Topology Metric
open scoped NNReal

variable {X : Type*} [MetricSpace X] {S : Set X} {x : X}

def stepSize (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def distanceCut (S : Set X) (n : ℕ) (x : X) := logProfile (stepSize n) (infDist x S)

def punctureWeight (S : Set X) (x : X) := 1 / (infDist x S * Real.log (8 / infDist x S))

theorem distanceCut_range (hd : infDist x S ≤ 2) (n : ℕ) :
    distanceCut S n x ∈ Icc (0:ℝ) 1 :=
  logProfile_range (stepSize_pos n) hd

theorem distanceCut_limit (hc : IsClosed S) (hn : S.Nonempty) (hx : x ∉ S) :
    Tendsto (fun n => distanceCut S n x) atTop (𝓝 1) :=
  logProfile_limit stepSize_zero ((hc.not_mem_iff_infDist_pos hn).mp hx)

theorem distanceCut_support (S : Set X) (n : ℕ) : tsupport (distanceCut S n) ⊆ Sᶜ := by
  intro x h hx
  apply not_mem_tsupport_iff_eventuallyEq.mpr _ h
  have ht : Tendsto (fun y => infDist y S) (𝓝 x) (𝓝 0) := by
    rw [← infDist_zero_of_mem hx]
    exact (continuous_infDist_pt S).continuousAt
  exact ht.eventually (logProfile_zero (stepSize_pos n))

theorem distanceCut_control (hc : IsClosed S) (hn : S.Nonempty) (hx : x ∉ S)
    (hd : infDist x S ≤ 2) (n : ℕ) :
    ∃ K : ℝ≥0, (K:ℝ) ≤ 2 * stepSize n * punctureWeight S x ∧
      ∃ U ∈ 𝓝 x, LipschitzOnWith K (distanceCut S n) U := by
  obtain ⟨K,hK,V,hV,hL⟩ := logProfile_local (stepSize_pos n)
    ((hc.not_mem_iff_infDist_pos hn).mp hx) hd
  let r := fun y => infDist y S
  have hf := lipschitz_infDist_pt S
  have hu : r ⁻¹' V ∈ 𝓝 x := hf.continuous.continuousAt.preimage_mem_nhds hV
  refine ⟨K,by simpa only [punctureWeight,mul_one_div] using hK,r ⁻¹' V,hu,?_⟩
  have h := hL.comp (s := r ⁻¹' V) hf.lipschitzOnWith (fun _ hy => hy)
  rw [mul_one] at h
  exact h

theorem distanceCut_lip (hc : IsClosed S) (hn : S.Nonempty)
    (hd : ∀ x, infDist x S ≤ 2) (n : ℕ) : LocallyLipschitz (distanceCut S n) := by
  intro x
  by_cases hx : x ∈ S
  · have h : x ∉ tsupport (distanceCut S n) := fun h => distanceCut_support S n h hx
    have he := not_mem_tsupport_iff_eventuallyEq.mp h
    refine ⟨0,{y | distanceCut S n y = 0},he,?_⟩
    intro y hy z hz
    rw [show distanceCut S n y = 0 from hy,show distanceCut S n z = 0 from hz,edist_self]
    exact zero_le _
  obtain ⟨L,_,h⟩ := distanceCut_control hc hn hx (hd x) n
  exact ⟨L,h⟩
end Levi.Transverse
