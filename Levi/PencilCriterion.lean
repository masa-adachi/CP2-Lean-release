import Levi.PencilParametric

/-!
# An intermediate criterion for the cone proof

The first result constructs a pencil whose ordinary metrics exist and
cannot satisfy all three sets of estimates. The second states a sufficient
set of analytic hypotheses for this intermediate argument.
Neither result uses the nonexistence theorems from the bundle argument.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set

variable {d : ℕ} {F : Form d} {M : Set P}

theorem metric_estimates_obstruction (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) (sides : PencilSides M) :
    ∃ v w u, GenericCenter F M v w u ∧ TangentTransverse F M v ∧ SimpleContacts F M v ∧
      Nonempty (SolvedPencil (centeredForm F v w u) (recenter M v w u)) ∧
      ∀ S : SolvedPencil (centeredForm F v w u) (recenter M v w u), IsEmpty S.Estimates := by
  obtain ⟨v,w,u,hc,htr,hj,hex,hno⟩ := solved_pencil_obstruction hred hs hr ht hboxes sides
  have hg := hc.geometry htr hs.compact (hc.normalized.simple_of_jet hj)
    (hboxes.straighten hr hc.normalized)
  have hm : (multiples (centeredForm F v w u)).Finite :=
    hc.normalized.atCenter.finite_multiple (fun _ => 0) (fun _ => 0) (hc.finite_simple _)
  have hk : IsClosed (badParameters (centeredForm F v w u) (recenter M v w u)) :=
    hm.isClosed.union hg.compact_values.isClosed
  exact ⟨v,w,u,hc,htr,hj,hex,fun S => ⟨fun H =>
    (hno S).false (H.variation hc.normalized.atCenter hg hk)⟩⟩

/-- Conditional criterion with all analytic assumptions on the actual
solutions. No a priori family of cuts, energy identity, or residue data
are needed. The final proof in PencilFinal uses weaker data at infinity. -/
theorem cone_metric_criterion (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) (sides : PencilSides M)
    (estimates : ∀ v w u, GenericCenter F M v w u → TangentTransverse F M v →
      SimpleContacts F M v →
      ∀ S : SolvedPencil (centeredForm F v w u) (recenter M v w u), Nonempty S.Estimates) :
    False := by
  obtain ⟨v,w,u,hc,htr,hj,⟨S⟩,hn⟩ := metric_estimates_obstruction hred hs hr ht hboxes sides
  exact (estimates v w u hc htr hj S).elim (hn S).false

end Levi.ConePencil
