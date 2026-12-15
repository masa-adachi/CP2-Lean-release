import Levi.ProjectiveClosure
import Levi.LinearCases

/-!
# Degree zero and degree one in the projective plane

The degree restriction and the compatibility of the defining form with
the atlas suffice. An invariant line is obtained from the coefficients.
-/
noncomputable section
namespace Levi.CP2
open Set Levi.FlowBox

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

theorem Form.low_degree (F : Form d) (hd : d ≤ 1) : ∃ L, F.Invariant L := by
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · exact Levi.LinearCases.invariant_degree_zero F.A F.entire
      (fun c v j => by simpa using F.hom c v j) F.radial
  · exact Levi.LinearCases.invariant_degree_one F.A F.entire F.hom F.radial

theorem Presents.low_degree (_h : Presents F B) (hd : d ≤ 1) :
    ∃ L, F.Invariant L := F.low_degree hd

theorem Presents.no_regular_compact_low_degree (h : Presents F B) (hd : d ≤ 1) :
    ¬ B.atlas.RegularCompact K := by
  obtain ⟨_,hL⟩ := h.low_degree hd
  exact h.no_regular_compact hL

theorem Presents.no_exceptional_low_degree (h : Presents F B) (hd : d ≤ 1) :
    ∀ K, ¬ B.atlas.Exceptional K := by
  obtain ⟨_,hL⟩ := h.low_degree hd
  exact h.no_exceptional hL

theorem Presents.leaf_closure_low_degree (h : Presents F B) (hd : d ≤ 1) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (h.no_exceptional_low_degree hd)

theorem Presents.no_levi_flat_low_degree (h : Presents F B) (hd : d ≤ 1) :
    ¬ B.LeviFlat K := fun hK => h.no_regular_compact_low_degree hd hK.regular_compact

end Levi.CP2
