import Levi.GraphGradient
import Levi.GraphDirection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Interior regularity in the local graph of the flat Laplacian

The first-derivative estimate applies to each directional derivative
once both components of a graph pair are continuously differentiable.
Since the ambient space has finite dimension, regularity of every such
derivative gives regularity of the full differential. The same estimate
therefore suffices at every finite order.
-/

namespace Levi.CP2.ConeMetric
open Set Filter Topology
open scoped ContDiff

variable {U : Set Vec} {f g : Vec → ℝ}

theorem GraphOn.gain (H : GraphOn U f g) (h : GradientBound) (ho : IsOpen U)
    (n : ℕ) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f U := by
  induction n generalizing f g with
  | zero => simpa only [Nat.cast_zero,zero_add] using H.c1 h ho
  | succ n ih =>
    rw [Nat.cast_succ] at hg ⊢
    have hf := H.c1 h ho
    have hg₁ : ContDiffOn ℝ 1 g U := hg.of_le le_add_self
    have hd := ((contDiffOn_succ_iff_fderiv_of_isOpen ho).mp hg).2.2
    refine (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
      ⟨hf.differentiableOn le_rfl,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro a
    exact ih (H.along ho hf hg₁ a) (contDiffOn_clm_apply.mp hd a)

theorem GraphOn.bootstrap (H : GraphOn U f g) (h : GradientBound) (ho : IsOpen U)
    (step : ∀ n : ℕ, ContDiffOn ℝ n f U → ContDiffOn ℝ n g U) :
    ∀ x ∈ U, ContDiffAt ℝ ∞ f x := by
  have hs : ContDiffOn ℝ ∞ f U := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact (H.c1 h ho).of_le (by simp)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact H.gain h ho n (step n ih)
  exact fun x hx => hs.contDiffAt (ho.mem_nhds hx)

end Levi.CP2.ConeMetric
