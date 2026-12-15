import Levi.PencilAnalyticPatch

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

/-- The local equation in one standard affine chart at each point. -/
structure SubmersionLeviFlat (M : Set P) : Prop where
  nonempty : M.Nonempty
  compact : IsCompact M
  local_model : ∀ p ∈ M, ∃ i, p ∈ (chart i).source ∧ ∃ f : ℂ × ℂ → ℂ,
    AnalyticAt ℂ f (chart i p) ∧ fderiv ℂ f (chart i p) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chart i p), (chart i).symm z ∈ M ↔ (f z).im = 0

end Levi.ConePencil
