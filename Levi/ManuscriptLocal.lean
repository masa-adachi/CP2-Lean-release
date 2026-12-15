import Levi.LocalAffine
import Levi.LocalCompare
import Levi.LocalField
import Levi.LocalObstruction

/-!
# Theorem A for holomorphic flow boxes in ordinary affine coordinates

The atlas is arbitrary, including the choice of its index type. There is
no prescribed homogeneous triple, no requirement on the size of the
singular set and no extension hypothesis at the uncovered points.
-/
namespace Levi.CP2
open Set Levi.FlowBox
variable {I : Type*} {B : Boxes P I} {L : P → P}

theorem ConeAtlas.exists_field (ha : ConeAtlas B) (hb : LiftedBoxes B) :
    ∃ L, CoordField B L := by
  classical
  have aux (p : P) : ∃ q : P, ∀ (i : I) (v : Vec), v ≠ 0 → point v ∈ (B.e i).source →
      point v = p → q = point (coeffT B i v) := by
    by_cases hp : B.atlas.regular p
    · obtain ⟨i,hi⟩ := hp
      obtain ⟨v,hv,h⟩ := mk_surjective p
      have hvp := (point_eq hv).trans h
      exact ⟨point (coeffT B i v),fun j w hw hj hw' =>
        ha.coeff_point hb i j v w hv hw (by rw [hvp]; exact hi) hj (hvp.trans hw'.symm)⟩
    · refine ⟨p, ?_⟩
      rintro i v _ hi rfl
      exact (hp ⟨i,hi⟩).elim
  choose L hL using aux
  exact ⟨L,fun i v hv hi => hL _ i v hv hi rfl⟩

theorem CoordField.directs (h : CoordField B L) (ha : ConeAtlas B) (hb : LiftedBoxes B) :
    Directs B L := by
  intro p hp
  refine ⟨h.line ha hb p hp,?_⟩
  rintro i hi z u hn rfl hu hc
  exact h.annihilate ha hb i z u _ hn hi hu.differentiableAt.hasDerivAt hc

theorem HolomorphicBoxes.noRegularCompact (h : HolomorphicBoxes B) (K : Set P) :
    ¬ B.atlas.RegularCompact K := by
  obtain ⟨L,hL⟩ := h.cone.exists_field h.lift
  exact (hL.directs h.cone h.lift).noRegularCompact h.lift

theorem HolomorphicBoxes.noExceptional (h : HolomorphicBoxes B) (K : Set P) :
    ¬ B.atlas.Exceptional K := fun he => h.noRegularCompact K he.toRegularCompact

/-- Every leaf closure meets the complement of the union of the flow boxes. -/
theorem Manuscript.theoremA_local (B : Boxes P I) (h : HolomorphicBoxes B)
    (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  by_contra hm
  exact h.noRegularCompact _ (B.atlas.regular_compact_of_leaf hp hm)

end Levi.CP2
