import Levi.BundleIntegral
import Levi.PathCriterion

/-!
# Leaf closures and exceptional minimal sets in the projective plane

This proof constructs the correction and both connections and integrates
the real part of the combined transgression in three affine charts.
Its analytic conclusion is Bundle.no_witness. No assertion about the
existence of a foliation tangent to a given smooth hypersurface is used.
-/
namespace Levi.CP2
open Set Levi.FlowBox

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}

/-- Proposition 2.2, at the level of the geometric obstruction. -/
theorem Presents.noWitness (h : Presents F B) : ¬ B.atlas.Witness K :=
  Bundle.no_witness h

/-- No compact, nonempty, saturated set contained in the regular locus. -/
theorem Presents.noRegularCompact (h : Presents F B) : ¬ B.atlas.RegularCompact K := by
  intro hr
  obtain ⟨S,_,hs⟩ := B.atlas.exists_exceptional hr
  exact h.noWitness (B.atlas.exceptional_witness h.singular h.no_compact_leaf hs)

/-- Theorem A in the given atlas. The reduction of the coefficients
is not needed once a compatible presentation is supplied. -/
theorem Presents.closure_hits (h : Presents F B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  by_contra miss
  exact h.noRegularCompact (B.atlas.regular_compact_of_leaf hp miss)

theorem Presents.noExceptional (h : Presents F B) : ∀ K, ¬ B.atlas.Exceptional K :=
  B.atlas.no_exceptional_iff.mpr h.closure_hits

/-- The path formulation, with no choice of atlas in the conclusion. -/
theorem Presents.hitsSingularities (h : Presents F B) : F.HitsSingularities :=
  h.no_exceptional_iff_paths.mp h.noExceptional

/-- The original target from Targets.lean. -/
theorem minimalSetConjecture : MinimalSetConjecture :=
  by
    intro d I F B _ h
    exact h.noExceptional

theorem Presents.noSmoothTangent (h : Presents F B)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0) (ht : F.Tangent K) :
    ¬ SmoothLeviFlat K :=
  fun hs => h.noRegularCompact (h.smooth_regular_compact hs reg ht)

theorem SmoothLeviFlat.not_extends (hs : SmoothLeviFlat K) : ¬ Extends K :=
  fun he => hs.obstructs_minimal he minimalSetConjecture

namespace Manuscript

theorem theoremA (F : Form d) (B : Boxes P I) (h : Presents F B)
    (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  h.closure_hits p hp

/-- The separate geometric input in Theorem B is the extension of the
smooth CR direction. The foliation obstruction is now a theorem. -/
theorem theoremB_of_extension (he : ∀ K, SmoothLeviFlat K → Extends K) :
    SmoothNonexistence :=
  smooth_of_extension he minimalSetConjecture

theorem theoremB_of_contact_germs (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  smooth_of_germs minimalSetConjecture ct mer flow

end Manuscript
end Levi.CP2
