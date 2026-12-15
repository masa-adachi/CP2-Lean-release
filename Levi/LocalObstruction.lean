import Levi.ExtensionCriteria
import Levi.ManuscriptFlow
import Levi.LocalRegular
import Levi.LocalSaturated
import Levi.LocalDirects
import Levi.TenGlobal

/-!
# A local obstruction near a compact set

No singularity model or algebraic presentation of the original direction
is required. After the local rationality argument, the reduced form on
the entire plane is used only as an auxiliary foliation.
-/
namespace Levi.CP2
open Set Levi.FlowBox
variable {K U : Set P} {L : P → P} {I : Type*} {B : Boxes P I}

/-- Nonconstant germs suffice, even with ramification. -/
theorem noCompactTangentDiscs (hc : IsCompact K) (hn : K.Nonempty)
    (ho : IsOpen U) (hs : K ⊆ U) (hl : ∀ x ∈ U, LineAt L x) :
    ¬ TangentDiscs K L := by
  intro ht
  obtain ⟨V,hKV,_,h⟩ := ConnectedLineField.near (ht.discs.connected hn hc) ho hs hl
  obtain ⟨_,_,hS,hnS,hSV,hp,hg⟩ :=
    Ten.slope_germs_of_discs ht.discs hc hn h.isOpen hKV h.lineAt
  obtain ⟨_,F,hr,hm⟩ := h.form_of_germs hS hnS hSV hp hg
  obtain ⟨_,_,presentation⟩ := F.hasPresentation
  have reg := hm.regular h.isOpen h.lineAt presentation hr
  exact presentation.noRegularCompact (ht.regularCompact hc hn hKV hm presentation reg)

theorem Directs.noRegularCompact (hl : Directs B L) (hb : LiftedBoxes B) :
    ¬ B.atlas.RegularCompact K := by
  intro hK
  have ho : IsOpen {x | B.atlas.regular x} := by
    simpa only [Levi.Minimal.Atlas.singular, Set.compl_setOf, not_not] using
      B.atlas.singular_closed.isOpen_compl
  exact noCompactTangentDiscs hK.compact hK.nonempty ho (fun _ hx => hK.regular hx)
    (fun x hx => (hl x hx).1) (hl.tangentDiscs hb hK)

end Levi.CP2
