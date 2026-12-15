import Levi.JExclusion
import Levi.JSectorEntry
import Levi.JForm
import Levi.Targets

/-!
# No exceptional minimal set for Jouanolou foliations on the projective plane

The sector analysis uses a compact extremum and first derivatives.
An exceptional set would have infinitely many intersections with the
coordinate line, which eliminates any need to track a trajectory from a
vertex for this theorem.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {d : ℕ} {S : Set Vec} {K : Set P}

theorem no_line_trapped (hd : 2 ≤ d) (hs : Trapped d S) {v : Vec} (hv : v ∈ S)
    (hx : v 0 ≠ 0) (hy : v 1 = 0) (hz : v 2 ≠ 0) : False := by
  obtain ⟨T,hT,_,_,hr,ha,hw⟩ := sector_entry hd hs hv hx hy hz
  exact hT.sector_impossible hd hr ha hw

theorem no_exceptional (hd : 2 ≤ d) (h : Presents (form d) B) :
    ∀ K, ¬ B.atlas.Exceptional K := by
  intro K hK
  obtain ⟨v,hv,hx,hy,hz⟩ := line_point h hK
  exact no_line_trapped hd (trapped h hK.toRegularCompact) hv hx hy hz

theorem leaf_closure (hd : 2 ≤ d) (h : Presents (form d) B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (no_exceptional hd h)

theorem no_regular_compact (hd : 2 ≤ d) (h : Presents (form d) B) :
    ¬ B.atlas.RegularCompact K := by
  intro hK
  obtain ⟨E,_,he⟩ := B.atlas.exists_exceptional hK
  exact no_exceptional hd h E he

theorem no_smooth_tangent (hd : 2 ≤ d) (h : Presents (form d) B)
    (reg : ∀ v (hv : v ≠ 0), mk v hv ∈ K → (form d).A v ≠ 0)
    (ht : (form d).Tangent K) : ¬ SmoothLeviFlat K :=
  fun hk => no_regular_compact hd h (h.smooth_regular_compact hk reg ht)

end Levi.CP2.Jouanolou
