import Levi.PencilSolved
import Levi.PencilSides

/-!
# Construct the ordinary metrics and isolate the variation problem

The only hypotheses on the hypersurface in the construction are
regular tangency, holomorphic plaque charts with a real transversal,
and the two open sides. No geometry, analysis or root data on the pencil
itself must be supplied for `construct_pencil`. The further variation
requirements are spelled out in `SolvedPencil.Variation`.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec}
  {ι : Type*} {B : Boxes P ι}

theorem GenericCenter.construct_pencil (hc : GenericCenter F M v w u)
    (h : Presents F B) (hM : B.atlas.RegularCompact M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (hboxes : RealBoxes F M) (sides : PencilSides M) :
    Nonempty (SolvedPencil (centeredForm F v w u) (recenter M v w u)) := by
  have ho : point ![0,0,1] ∉ recenter M v w u := by
    rw [hc.normalized.mem_recenter (nonzero_of_coord (i := 2) one_ne_zero)]
    simpa [centeredMap_apply] using hc.outside
  apply Classical.nonempty_pi.mpr
  intro t
  apply Classical.nonempty_pi.mpr
  intro ht
  obtain ⟨D⟩ := (sides.recenter hc.normalized).charts ho (hc.affine_meets h hM t)
    (fun b hb => hboxes.affine_straightening hr hc.normalized hb
      (fun hz => ht (.inr ⟨(t,b),⟨hb,hz⟩,rfl⟩)))
  have hs := D.straight hc hboxes hr ht
  choose H hH using fun i => (hs i).solve_all (D.opened i) (D.bounded i)
    (fun z _ => omittedP_hol (centeredForm F v w u) t (D.a i) z)
    (fun z hz => omittedP_ne ho ht ((D.boundary i z hz).self_of_nhds.mp hz))
  exact ⟨D,hs,H,fun i => (hH i).1,fun i => (hH i).2.2⟩

/-- Both assertions concern the very same pencil. The ordinary metrics
exist, and any family of them lacks at least one of the variation data. -/
theorem solved_pencil_obstruction (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) (sides : PencilSides M) :
    ∃ v w u, GenericCenter F M v w u ∧ TangentTransverse F M v ∧ SimpleContacts F M v ∧
      Nonempty (SolvedPencil (centeredForm F v w u) (recenter M v w u)) ∧
      ∀ S : SolvedPencil (centeredForm F v w u) (recenter M v w u), IsEmpty S.Variation := by
  obtain ⟨v,w,u,hc,htr,hj,he⟩ := exists_obstructed_pencil hred hs hr ht hboxes
  obtain ⟨_,_,h⟩ := F.hasPresentation
  refine ⟨v,w,u,hc,htr,hj,hc.construct_pencil h (h.smooth_regular_compact hs hr ht)
    hr hboxes sides,fun S => ⟨fun H => ?_⟩⟩
  exact he.false (S.atlas hc.normalized.atCenter H)

/-- A conditional nonexistence criterion. The last hypothesis packages the
family-level estimates. See the definitions of `Distinguished`,
`CutCharts` and `Degeneration` for its precise content. -/
theorem cone_pencil_nonexistence (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) (sides : PencilSides M)
    (variation : ∀ v w u, GenericCenter F M v w u → TangentTransverse F M v →
      SimpleContacts F M v →
      ∀ S : SolvedPencil (centeredForm F v w u) (recenter M v w u), Nonempty S.Variation) :
    False := by
  obtain ⟨v,w,u,hc,htr,hj,⟨S⟩,he⟩ := solved_pencil_obstruction hred hs hr ht hboxes sides
  exact (variation v w u hc htr hj S).elim (he S).false

end Levi.ConePencil
