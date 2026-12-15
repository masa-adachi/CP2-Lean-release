import Levi.ManuscriptLocal
import Levi.ManuscriptSmooth

/-!
# The two conclusions in the complex projective plane

For individual statements import Levi.ManuscriptLocal (A in affine
coordinates), Levi.ManuscriptFlow (A for forms and paths), or
Levi.ManuscriptSmooth (B). The definitions of the original propositions
are in Levi.Targets.
-/
namespace Levi.CP2
open Set

/-- Original goals, using homogeneous forms and holomorphic plaques. -/
theorem both_conjectures : MinimalSetConjecture ∧ SmoothNonexistence :=
  ⟨minimalSetConjecture, smoothNonexistence⟩

/-- The conclusions in local coordinates. No homogeneous 1-form,
extension hypothesis or holomorphic parametrization of real plaques
occurs in the statement. -/
theorem both_local :
    (∀ {I : Type*} (B : Levi.FlowBox.Boxes P I), HolomorphicBoxes B →
      ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) ∧
    (∀ K : Set P, ¬ RealPlaqueLeviFlat K) :=
  ⟨fun {_} B h => Manuscript.theoremA_local B h, noRealPlaqueLeviFlat⟩

end Levi.CP2
