import Levi.Smooth

/-!
# Real analytic defining functions in projective coordinates

Only a regular real analytic defining equation is required at each
point. The definition does not specify a holomorphic flattening.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

structure AnalyticHypersurface (M : Set P) : Prop where
  nonempty : M.Nonempty
  compact : IsCompact M
  defining : ∀ p ∈ M, ∃ i, p ∈ (chart i).source ∧ ∃ f : ℂ × ℂ → ℝ,
    AnalyticAt ℝ f (chart i p) ∧ fderiv ℝ f (chart i p) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chart i p), (chart i).symm z ∈ M ↔ f z = 0

end Levi.ConePencil
