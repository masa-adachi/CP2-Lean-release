import Levi.Smooth

/-!
# Holomorphic flattenings of a real hypersurface in the projective plane

The local model is the real slice in one of two holomorphic coordinates.
There is no fixed foliation or choice of sides in these definitions.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set

/-- A holomorphic coordinate chart flattening the hypersurface at p. -/
structure AnalyticPatch (M : Set P) (p : P) where
  e : PartialHomeomorph (ℂ × ℂ) P
  src : 0 ∈ e.source
  center : e 0 = p
  flat : ∀ a ∈ e.source, e a ∈ M ↔ a.1.im = 0
  hol : ∀ a ∈ e.source, ∀ i, e a ∈ (chart i).source →
    AnalyticAt ℂ (chart i ∘ e) a ∧
    AnalyticAt ℂ (e.symm ∘ (chart i).symm) (chart i (e a))

/-- A nonempty compact hypersurface given by holomorphic flattenings. -/
structure AnalyticLeviFlat (M : Set P) : Prop where
  nonempty : M.Nonempty
  compact : IsCompact M
  patches : ∀ p ∈ M, Nonempty (AnalyticPatch M p)

end Levi.ConePencil
