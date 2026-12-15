import Levi.ClosestPair
import Levi.Smooth

/-!
# Consequences of projective intersection

Nonempty compact sets carrying nonconstant disc germs are connected.
A family of nonempty closed subsets of such a set has a common point
if every member retains the ambient disc germs. For a regular atlas
with holomorphic lifts, any exceptional minimal set is the least
nonempty compact saturated subset of the regular locus.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {K L M : Set P}

theorem RetainsDiscs.inter (hl : RetainsDiscs K L) (hm : RetainsDiscs K M) :
    RetainsDiscs K (L ∩ M) := by
  rintro v ⟨hn,hL,hM⟩ ha hin
  filter_upwards [hl v ⟨hn,hL⟩ ha hin, hm v ⟨hn,hM⟩ ha hin] with z hz hz'
  exact ⟨hz.choose,hz.choose_spec,hz'.choose_spec⟩

/-- Finite intersections retain discs, which gives the finite intersection
property by the closest-pair theorem. Compactness removes the finiteness
restriction. No countability assumption on the family is used. -/
theorem common_point {K : Set P} (hd : HasDiscs K) (hn : K.Nonempty) (hc : IsCompact K)
    {ι : Type*} (S : ι → Set P) (sub : ∀ i, S i ⊆ K) (ne : ∀ i, (S i).Nonempty)
    (closed : ∀ i, IsClosed (S i)) (ret : ∀ i, RetainsDiscs K (S i)) :
    ∃ p ∈ K, ∀ i, p ∈ S i := by
  classical
  have aux (s : Finset ι) :
      (K ∩ ⋂ i ∈ s, S i).Nonempty ∧ RetainsDiscs K (K ∩ ⋂ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show K ∩ ⋂ i ∈ (∅ : Finset ι), S i = K by simp]
      exact ⟨hn,fun _ _ _ hin => hin⟩
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert, inter_left_comm]
      have comp := hc.inter_right (isClosed_biInter (s := (s : Set ι)) fun j _ => closed j)
      exact ⟨(hd.restrict (sub i) (ret i)).intersects (hd.restrict inter_subset_left ih.2)
        (ne i) ih.1 (closed i).isCompact comp, (ret i).inter ih.2⟩
  obtain ⟨p,hp,h⟩ := hc.inter_iInter_nonempty S closed (fun s => (aux s).1)
  exact ⟨p,hp,mem_iInter.mp h⟩

/-- The lift of a disc remains in any relatively open part containing
its center, after shrinking the parameter disc. -/
theorem HasDiscs.open_part (hd : HasDiscs K) (ho : IsOpen L) :
    HasDiscs (K ∩ L) := by
  rintro p ⟨hp,hl⟩
  obtain ⟨v,hv,he,ha,hin,hne⟩ := hd p hp
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) ∈ L :=
    ((continuousAt_point hv).comp ha.continuousAt).preimage_mem_nhds
      (ho.mem_nhds (by rw [Function.comp_apply, point_eq hv, he]; exact hl))
  refine ⟨v,hv,he,ha,?_,hne⟩
  filter_upwards [hin,hu] with z hz hu'
  exact ⟨hz.choose,hz.choose_spec,by rwa [← point_eq hz.choose]⟩

theorem HasDiscs.connected (hd : HasDiscs K) (hn : K.Nonempty) (hc : IsCompact K) :
    IsConnected K := by
  refine ⟨hn,?_⟩
  intro U V hu hv hcvr hU hV
  by_contra h
  have eu : K ∩ U = K ∩ Vᶜ := by
    ext x
    exact ⟨fun hx => ⟨hx.1,fun hm => h ⟨x,hx.1,hx.2,hm⟩⟩,
      fun hx => ⟨hx.1,(hcvr hx.1).resolve_right hx.2⟩⟩
  have ev : K ∩ V = K ∩ Uᶜ := by
    ext x
    exact ⟨fun hx => ⟨hx.1,fun hm => h ⟨x,hx.1,hm,hx.2⟩⟩,
      fun hx => ⟨hx.1,(hcvr hx.1).resolve_left hx.2⟩⟩
  obtain ⟨p,⟨hp,hu'⟩,_,hv'⟩ := (hd.open_part hu).intersects (hd.open_part hv) hU hV
    (by rw [eu]; exact hc.inter_right hv.isClosed_compl)
    (by rw [ev]; exact hc.inter_right hu.isClosed_compl)
  exact h ⟨p,hp,hu',hv'⟩

theorem SmoothLeviFlat.connected (h : SmoothLeviFlat K) : IsConnected K :=
  h.discs.connected h.nonempty h.compact

theorem SmoothLeviFlat.intersects (h : SmoothLeviFlat K) (g : SmoothLeviFlat L) :
    (K ∩ L).Nonempty :=
  h.discs.intersects g.discs h.nonempty g.nonempty h.compact g.compact

variable {I : Type*} {B : Boxes P I}

/-- A least element, even when the second compact set is not minimal. -/
theorem LiftedBoxes.exceptional_subset (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    (hL : B.atlas.RegularCompact L) : K ⊆ L := by
  have hn := (h.discs hK.regular hK.saturated).intersects (h.discs hL.regular hL.saturated)
    hK.nonempty hL.nonempty hK.compact hL.compact
  have hkl : B.atlas.RegularCompact (K ∩ L) :=
    ⟨hn,hK.compact.inter_right hL.compact.isClosed,fun _ hp => hK.regular hp.1,
      fun _ _ hp he => ⟨hK.saturated hp.1 he,hL.saturated hp.2 he⟩⟩
  exact (hK.minimal hkl inter_subset_left).trans inter_subset_right

theorem LiftedBoxes.exceptional_unique (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    (hL : B.atlas.Exceptional L) : K = L :=
  Subset.antisymm (h.exceptional_subset hK hL.toRegularCompact)
    (h.exceptional_subset hL hK.toRegularCompact)

theorem LiftedBoxes.exists_unique_exceptional (h : LiftedBoxes B)
    (hK : B.atlas.RegularCompact K) : ∃! L, B.atlas.Exceptional L := by
  obtain ⟨L,_,hL⟩ := B.atlas.exists_exceptional hK
  exact ⟨L,hL,fun _ hM => h.exceptional_unique hM hL⟩

theorem LiftedBoxes.exceptional_or_singular (h : LiftedBoxes B)
    (hK : B.atlas.Exceptional K) {p : P} (hp : B.atlas.regular p) :
    K ⊆ closure (B.atlas.leaf p) ∨ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  or_iff_not_imp_right.mpr fun hn =>
    h.exceptional_subset hK (B.atlas.regular_compact_of_leaf hp hn)

theorem LiftedBoxes.regular_connected (h : LiftedBoxes B) (hK : B.atlas.RegularCompact K) :
    IsConnected K := (h.discs hK.regular hK.saturated).connected hK.nonempty hK.compact

end Levi.CP2
