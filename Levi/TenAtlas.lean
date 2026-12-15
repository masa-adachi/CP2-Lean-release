import Levi.TenAtlasLocal

/-!
# Finite bidisks controlling every boundary circle

Compactness is used twice. First we collect all disk boundaries into a
single compact subset of the interior. Then finitely many half bidisks
cover that subset, with their full bidisks still in the original compact
set. The two choices may refer to arbitrary members of a given cover.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

variable {C : Set P}

theorem compact_boundaries (hc : IsCompact C) (hp : Pushed C)
    (V : P → Set P) (hv : ∀ x ∈ C, V x ∈ 𝓝 x) :
    ∃ B, IsCompact B ∧ B ⊆ interior C ∧
      ∀ y ∈ C, ∃ (v : ℂ → Vec) (p : P), p ∈ C ∧ Nice (V p) v ∧ point (v 0) = y ∧
        ∀ z : ℂ, ‖z‖ = 1 → point (v z) ∈ B := by
  choose B hB hsub hloc using fun x : C => disk_at hp x.property (hv x x.property)
  let N (x : C) := {y | ∃ v : ℂ → Vec, Nice (V x) v ∧ point (v 0) = y ∧
    ∀ z : ℂ, ‖z‖ = 1 → point (v z) ∈ B x}
  obtain ⟨t,ht⟩ := hc.elim_nhds_subcover' (fun x hx => N ⟨x,hx⟩) (fun x hx => hloc ⟨x,hx⟩)
  refine ⟨⋃ x ∈ t, B x, t.finite_toSet.isCompact_biUnion (fun x _ => hB x),
    iUnion₂_subset (fun x _ => hsub x),?_⟩
  intro y hy
  obtain ⟨x,hx,v,hv',he,hz⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨v,x,x.property,hv',he,fun z h => mem_iUnion₂.mpr ⟨x,hx,hz z h⟩⟩

theorem atlas (hc : IsCompact C) (hp : Pushed C)
    (V : P → Set P) (hv : ∀ x ∈ C, V x ∈ 𝓝 x) :
    ∃ I : Type, ∃ _ : Fintype I, Nonempty (Atlas C V I) := by
  classical
  obtain ⟨B,hB,hsub,hdisks⟩ := compact_boundaries hc hp V hv
  have hBC : B ⊆ C := hsub.trans interior_subset
  choose w hw hi hloc using fun x : B => bidisk (hsub x.property) (hv x (hBC x.property))
  let N (x : B) := {y | ∃ z : D₂, ‖z‖ ≤ 1/2 ∧ point (w x z) = y}
  obtain ⟨t,ht⟩ := hB.elim_nhds_subcover' (fun x hx => N ⟨x,hx⟩) (fun x hx => hloc ⟨x,hx⟩)
  refine ⟨↥t,inferInstance,⟨⟨fun i => w i.val,fun i =>
    ⟨i.val,hBC i.val.property,hw i.val⟩,fun i => hi i.val,?_⟩⟩⟩
  intro x hx
  obtain ⟨v,p,hp',hv',he,hz⟩ := hdisks x hx
  refine ⟨v,p,hp',hv',he,?_⟩
  intro z h
  obtain ⟨u,hu,y,hy⟩ := mem_iUnion₂.mp (ht (hz z h))
  exact ⟨⟨u,hu⟩,y,hy⟩

end Levi.CP2.Ten
