import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Local control of coefficients in the product rule

A finite family of continuous linear terms and scalar terms admits a
single bound near the base point, uniform in the transverse covector.
-/

namespace Levi.CP2
open Filter Topology

theorem mixed_coefficients {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
    {Z : Fin n → X → (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ} {d : Fin n → X → ℝ}
    (hZ : ∀ l, ContinuousAt (Z l) x) (hd : ∀ l, ContinuousAt (d l) x) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ l, ∀ v : ℂ →L[ℝ] ℝ,
      |Z l y v| ≤ M * ‖v‖ ∧ |d l y| ≤ M := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun l => max ‖Z l x‖ |d l x|)).bddAbove
  refine ⟨C + 1,eventually_all.mpr fun l => ?_⟩
  have h : max ‖Z l x‖ |d l x| < C + 1 := lt_of_le_of_lt (hC ⟨l,rfl⟩) (lt_add_one _)
  have hz : ContinuousAt (fun y => ‖Z l y‖) x := ContinuousAt.norm (f := Z l) (hZ l)
  have ht := hz.tendsto.max (hd l).abs.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds h)] with y hy v
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  refine ⟨?_,h₂.le⟩
  rw [← Real.norm_eq_abs]
  exact ((Z l y).le_opNorm v).trans (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _))

end Levi.CP2
