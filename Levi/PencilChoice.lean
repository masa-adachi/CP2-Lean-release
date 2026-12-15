import Levi.PencilSelection
import Levi.PencilRealCharts

/-!
# From the original homogeneous form to the centered obstruction

All the real contact assumptions of `no_pencil_atlas` now follow from
local charts in the original surface, after suitable center selection.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec}

theorem RealBoxes.straighten (h : RealBoxes F M)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ M → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u)
    (p : ℂ × ℂ) (hp : p ∈ contactLocus (centeredForm F v w u) (recenter M v w u)) :
    RealStraightening (centeredForm F v w u) (recenter M v w u) p := by
  have hm := (hc.mem_recenter (x := ![p.1,1,p.2]) (nonzero_of_coord (i := 1) one_ne_zero)).mp hp.1
  obtain ⟨D,hD⟩ := h _ hm
  obtain ⟨a,ha,he⟩ := D.covers _ hm hD
  have hg := hr _ (D.nonzero _ ha) (by rw [← point_eq,he]; exact hm)
  exact hc.realStraightening (L := D.L) (a := a) hp hg (D.hol _ ha) (D.nonzero _ ha) he
    (D.immersion _ ha) ((D.openS.eventually_mem ha).mono fun q hq => (D.real q hq).mp)
    ((D.openS.eventually_mem ha).mono fun q hq => D.tangent q hq)

/-- Without any parameter estimates, the pencil can be selected so that
its local metric data cannot all exist. -/
theorem exists_obstructed_pencil (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) :
    ∃ v w u, GenericCenter F M v w u ∧ TangentTransverse F M v ∧ SimpleContacts F M v ∧
      IsEmpty (PencilAtlas (centeredForm F v w u) (recenter M v w u)) := by
  obtain ⟨v,w,u,hc,htr,hj⟩ := select_center hred hs hr ht hboxes
  exact ⟨v,w,u,hc,htr,hj,hc.no_atlas htr hs.compact hj
    (hboxes.straighten hr hc.normalized)⟩

end Levi.ConePencil
