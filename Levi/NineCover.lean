import Levi.NineInverse
import Levi.NineBasic
import Levi.NineStrong

/-!
# Closed graph boxes with a common finite subcover

The distinguished center may be chosen before taking the finite subcover.
Each closed box sits inside the region of the ambient parameter recovery
and the graph identities. This leaves room for a displacement in the
plaque variable even at a boundary point of the closed box.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Metric Filter Topology Levi.Jets

variable {K : Set P} {L : P → P}

private theorem patch_at {x : P} (A : GraphView K x)
    (hs : Strong A) (hc : A.Covers) (ht : Nonempty (SlopeFrame A L)) :
    ∃ D : Patch K, D.x = x ∧ Nonempty (SlopeFrame D.A L) ∧
      ∀ᶠ y in 𝓝 x, y ∈ K → ∃ q ∈ closedBall (0 : X) D.r, loc D.A q = y := by
  obtain ⟨d,hd,hu⟩ := Metric.eventually_nhds_iff.mp (good_near A hc).eventually_nhds
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  let D : Patch K := ⟨x,A,hs,r,hr,fun _ h => hu ((mem_closedBall.mp h).trans_lt hr')⟩
  refine ⟨D,rfl,ht,?_⟩
  filter_upwards [A.e.open_source.mem_nhds A.src,hc r hr] with y hy hy' hk
  obtain ⟨z,hz,t,ht',he⟩ := hy' hk
  have hm : dist (z,t) (0 : X) < r := by
    rw [Prod.dist_eq]
    exact max_lt hz ht'
  refine ⟨(z,t),mem_closedBall.mpr hm.le,?_⟩
  change A.e.symm (z,A.f (z,t)) = y
  rw [← he,A.e.left_inv hy]

theorem finite_cover_of_framed (hc : IsCompact K)
    (ha : ∀ p : K, ∃ A : GraphView K p, Strong A ∧ A.Covers ∧ Nonempty (SlopeFrame A L))
    (p : K) :
    ∃ I : Type, Finite I ∧ ∃ (D : I → Patch K) (i : I),
      (∀ y ∈ K, ∃ j : I, ∃ q ∈ closedBall (0:X) (D j).r, loc (D j).A q = y) ∧
      (D i).x = p.val ∧ Nonempty (SlopeFrame (D i).A L) := by
  classical
  choose A hA using ha
  choose D hD using fun v : K => patch_at (A v) (hA v).1 (hA v).2.1 (hA v).2.2
  let U (v : K) := {y : P | y ∈ K → ∃ q ∈ closedBall (0 : X) (D v).r, loc (D v).A q = y}
  obtain ⟨s,hs⟩ := hc.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => (hD ⟨x,hx⟩).2.2)
  let t := insert p s
  refine ⟨↥t,inferInstance,fun i => D i.val,⟨p,Finset.mem_insert_self _ _⟩,?_,
    (hD p).1,(hD p).2.1⟩
  intro y hy
  obtain ⟨v,hv,he⟩ := mem_iUnion₂.mp (hs hy)
  exact ⟨⟨v,Finset.mem_insert_of_mem hv⟩,he hy⟩

theorem patches (hs : SmoothLeviFlat K) (hl : ∀ q ∈ K, ConormalAt K q (L q)) (p : K) :
    ∃ I : Type, Finite I ∧ ∃ (D : I → Patch K) (i : I),
      (∀ y ∈ K, ∃ j : I, ∃ q ∈ closedBall (0:X) (D j).r, loc (D j).A q = y) ∧
      (D i).x = p.val ∧ Nonempty (SlopeFrame (D i).A L) := by
  apply finite_cover_of_framed hs.compact _ p
  intro v
  obtain ⟨S⟩ := hs.patches v v.property
  exact framed S hl

end Levi.CP2.Nine
