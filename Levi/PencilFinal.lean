import Levi.PencilOrdinaryLimits
import Levi.PencilExceptionalMetric
import Levi.PencilSurvivorDistinguished
import Levi.PencilConstruction

/-!
# The cone metric obstruction for a foliated real hypersurface

All comparison metrics, ordinary derivatives, boundary estimates,
degenerating limits and the residue at infinity are obtained from the
pencil constructed here. The argument uses no global extension theorem.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec}

/-- Joint continuity on all ordinary fibers precedes parameter differentiation. -/
theorem GenericCenter.ordinary_base (hc : GenericCenter F M v w u)
    (hs : SmoothLeviFlat M) (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (h : RealBoxes F M) (sides : PencilSides M)
    (htr : TangentTransverse F M v) (hj : SimpleContacts F M v)
    (S : SolvedPencil (centeredForm F v w u) (recenter M v w u)) : S.OrdinaryBase := by
  obtain ⟨_,_,hB⟩ := F.hasPresentation
  have hg := hc.geometry htr hs.compact (hc.normalized.simple_of_jet hj)
    (h.straighten hr hc.normalized)
  have hk := hc.closed_bad htr hs.compact hj hr h
  refine ⟨hg.compact.isClosed,hg.offCenter,hk,?_⟩
  intro a t s h₁ h₂
  have hmeet := hc.affine_meets hB (hB.smooth_regular_compact hs hr ht) t
  have C := h.fiberControl hr hc.normalized (sides.recenter hc.normalized)
    hg.compact.isClosed hg.offCenter S hmeet
  exact C.local_continuous hk h₁ h₂

/-- The pencil contradiction with only geometric input. -/
theorem cone_metric_nonexistence (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (h : RealBoxes F M) (sides : PencilSides M) : False := by
  obtain ⟨v,w,u,hc,htr,hj⟩ := select_center hred hs hr ht h
  obtain ⟨_,_,hB⟩ := F.hasPresentation
  have hK := hB.smooth_regular_compact hs hr ht
  obtain ⟨S⟩ := hc.construct_pencil hB hK hr h sides
  have hg := hc.geometry htr hs.compact (hc.normalized.simple_of_jet hj)
    (h.straighten hr hc.normalized)
  have R := hc.ordinary_base hs hr ht h sides htr hj S
  have H := fun z hz i => hc.ordinary_domain hs hr ht h sides htr hj S (z := z) hz i
  have hl : S.ScalarLimits := fun t ht i w hw e _ => (H t ht i).moving R ht w hw e
  have hd := hc.degeneration hs hr ht h sides htr hj S hl
  let K := sides.recenter hc.normalized
  have hi := h.distinguished_sides hr hc.normalized K (hc.distinguished_meets hB hK)
    hg.distinguished
  exact S.no_estimates_of_sides (SolvedPencil.ordinary_estimates R H) hc.normalized.atCenter
    hg (hc.finite_simple _) (fun z _ => hd z) K hi

end Levi.ConePencil
