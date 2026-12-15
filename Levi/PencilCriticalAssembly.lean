import Levi.PencilMorse
import Levi.PencilSpatialCharts
import Levi.PencilSurvivor

/-!
# Degeneration of the solved pencil

A limiting fiber has two kinds of relevant points. At an interior point
a fixed opposite-side chart gives control of the metric and its first
spatial derivatives. At a real contact the Morse chart instead supplies
the boundary estimate, including the change of conormal frame. The only
parameter regularity used here is joint differentiability away from the
exceptional set.
-/

noncomputable section
namespace Levi.ConePencil.GenericCenter
open Levi.CP2 Set

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec}
    (hc : GenericCenter F M v w u)

include hc

/-- The exceptional parameters of the actual centered form are compact
and thin. The two summands are the multiple roots and real contacts. -/
theorem compact_thin_bad (htr : TangentTransverse F M v) (hk : IsCompact M)
    (hj : SimpleContacts F M v) (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (h : RealBoxes F M) :
    IsCompact (badParameters (centeredForm F v w u) (recenter M v w u)) ∧
      Thin (badParameters (centeredForm F v w u) (recenter M v w u)) := by
  have hg := hc.geometry htr hk (hc.normalized.simple_of_jet hj)
    (h.straighten hr hc.normalized)
  have hm : (multiples (centeredForm F v w u)).Finite :=
    hc.normalized.atCenter.finite_multiple (fun _ => 0) (fun _ => 0) (hc.finite_simple _)
  exact ⟨hm.isCompact.union hg.compact_values,(Thin.of_finite hm).union hg.thin⟩

theorem closed_bad (htr : TangentTransverse F M v) (hk : IsCompact M)
    (hj : SimpleContacts F M v) (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (h : RealBoxes F M) :
    IsClosed (badParameters (centeredForm F v w u) (recenter M v w u)) :=
  (hc.compact_thin_bad htr hk hj hr h).1.isClosed

/-- Both alternatives of the degeneration theorem hold on every
limiting cut of the same solved pencil. -/
theorem degeneration (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (h : RealBoxes F M) (sides : PencilSides M)
    (htr : TangentTransverse F M v) (hj : SimpleContacts F M v)
    (S : SolvedPencil (centeredForm F v w u) (recenter M v w u))
    (hS : S.ScalarLimits) (z : ℂ) :
    Degeneration (centeredForm F v w u) (recenter M v w u) S.U
      (badParameters (centeredForm F v w u) (recenter M v w u)) z := by
  obtain ⟨_,_,hB⟩ := F.hasPresentation
  have hmeet := hc.affine_meets hB (hB.smooth_regular_compact hs hr ht) z
  have hg := hc.geometry htr hs.compact (hc.normalized.simple_of_jet hj)
    (h.straighten hr hc.normalized)
  have hk := hc.closed_bad htr hs.compact hj hr h
  let K := sides.recenter hc.normalized
  have C := h.fiberControl hr hc.normalized K hg.compact.isClosed hg.offCenter S hmeet
  refine ⟨fun _ hx => C.affine hx,?_⟩
  intro c hp
  obtain ⟨D⟩ := h.morse_chart hr hc.normalized hj hp
  exact D.boundary_contact S (S.affine_local_lower K hg.offCenter (p := (z,c)) C.both)
    (fun _ ht _ hm => (S.affine_C1 hg.compact.isClosed ht hm hk hS).differentiableAt le_rfl)

end Levi.ConePencil.GenericCenter
