import Levi.LeafPath
import Levi.PathLeaf
import Levi.PathClosure
import Levi.LocalEquation

/-!
# The two notions of leaf agree at every regular point

The path formulation treats a singular starting point as reachable from itself.
The atlas uses nonempty chains of plaques. Thus equality of the two leaves is
stated at regular points, and the global closure criterion handles the singular
case separately.
-/
noncomputable section
namespace Levi.CP2
open Levi.FlowBox Set Filter Topology

variable {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I} {p : P}

theorem Presents.pathLeaf_eq (h : Presents F B) (hp : B.atlas.regular p) :
    F.pathLeaf p = B.atlas.leaf p := by
  refine Subset.antisymm ?_ (h.leaf_subset_path p)
  intro q hq
  change Travel F p q at hq
  induction hq with
  | start => exact B.atlas.self_leaf hp
  | next hu _ ih => exact B.atlas.leaf_trans ih (h.leaf_of_path _ hu.reg hu.tangent)

theorem Presents.leaf_independent {J : Type*} {C : Boxes P J}
    (h : Presents F B) (k : Presents F C) (hp : B.atlas.regular p) :
    B.atlas.leaf p = C.atlas.leaf p := by
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  rw [← h.pathLeaf_eq hp, k.pathLeaf_eq ((k.regular v hv).mpr ((h.regular v hv).mp hp))]

def Form.HitsSingularities (F : Form d) : Prop :=
  ∀ p : P, ∃ v ∈ cone (closure (F.pathLeaf p)), F.A v = 0

theorem Presents.no_exceptional_iff_paths (h : Presents F B) :
    (∀ K, ¬ B.atlas.Exceptional K) ↔ F.HitsSingularities := by
  rw [B.atlas.no_exceptional_iff]
  constructor
  · intro ha p
    by_cases hp : B.atlas.regular p
    · obtain ⟨x,hx,hs⟩ := ha p hp
      obtain ⟨v,hv,rfl⟩ := mk_surjective x
      rw [h.pathLeaf_eq hp]
      exact ⟨v,⟨hv,hx⟩,by_contra fun hne => hs ((h.regular v hv).mpr hne)⟩
    · obtain ⟨v,hv,rfl⟩ := mk_surjective p
      exact ⟨v,⟨hv,subset_closure Travel.start⟩,by_contra fun hne => hp ((h.regular v hv).mpr hne)⟩
  · intro ha p hp
    obtain ⟨v,hv,hz⟩ := ha p
    rw [h.pathLeaf_eq hp] at hv
    obtain ⟨hn,hv⟩ := hv
    exact ⟨_,hv,fun hr => (h.regular v hn).mp hr hz⟩

theorem minimal_iff_paths :
    MinimalSetConjecture ↔ ∀ {d : ℕ} (F : Form d), F.Reduced →
      (∃ (I : Type) (B : Boxes P I), Presents F B) → F.HitsSingularities := by
  constructor
  · rintro h d F hr ⟨I,B,hp⟩
    exact hp.no_exceptional_iff_paths.mp (h F B hr hp)
  · intro h d I F B hr hp
    exact hp.no_exceptional_iff_paths.mpr (h F hr ⟨I,B,hp⟩)

theorem Presents.paths_of_local_cover (h : Presents F B) {U : Set P}
    (ho : IsOpen U) (hne : (B.atlas.leaf p ∩ U).Nonempty)
    (hc : CountableRealCover (B.atlas.leaf p ∩ U)) : F.HitsSingularities :=
  h.no_exceptional_iff_paths.mp
    (h.no_exceptional_of_curve (h.invariant_of_local_cover ho hne hc))

theorem Presents.jouanolou_root (hd : 2 ≤ d) (h : Presents (Jouanolou.form d) B)
    (hp : B.atlas.regular p) :
    ∃ ζ : ℂ, ζ ^ (d^2+d+1) = 1 ∧ Jouanolou.singularPoint d ζ ∈ closure (B.atlas.leaf p) := by
  rw [← h.pathLeaf_eq hp]
  exact Jouanolou.path_root hd p

end Levi.CP2
