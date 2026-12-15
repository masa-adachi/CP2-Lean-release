import Levi.PencilSurvivorProfile
import Levi.PencilSideBoundsExtra

/-!
# Interior convergence and continuity for the constructed pencil

Both the upper and the lower estimates are intrinsic to fixed planar
frames on the two sides. At ordinary parameters the limiting jets must
be the actual jets, since the parameter itself belongs to the filter.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {K : Set P} {z : ℂ} {v w u : Vec}

theorem RealBoxes.fiberControl (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (sides : PencilSides (recenter K v w u))
    (hcl : IsClosed (recenter K v w u)) (hcen : point ![0,0,1] ∉ recenter K v w u)
    (S : SolvedPencil (centeredForm F v w u) (recenter K v w u))
    (hmeet : ∃ c, affinePoint (z,c) ∈ recenter K v w u) :
    S.FiberControl sides z := by
  have hb := h.limiting_sides hr hc sides hmeet
  refine ⟨hc.atCenter,hcen,hcl,hb,fun i a ha x hx => S.side_lower_at sides hcen i ha hx,?_⟩
  intro c hm
  obtain ⟨A⟩ := h.collar_frame hr hc hm
  exact A.profile hc.atCenter S (S.affine_local_lower sides hcen (p := (z,c)) hb)

namespace SolvedPencil.FiberControl

variable {M : Set P} {S : SolvedPencil F M} {sides : PencilSides M}
    (B : S.FiberControl sides z)
include B

theorem local_jet {a s : ℂ} (hk : IsClosed (badParameters F M))
    (hz : z ∉ badParameters F M) (hm : omittedPoint z a s ∉ M) :
    ContinuousAt (fun p : ℂ × ℂ => (S.localU a p,
      fiberGradient (fun y => S.localU a (p.1,y)) p.2)) (z,s) := by
  obtain ⟨A⟩ := B.omitted a hm
  exact A.continuousAt (hk.isOpen_compl.mem_nhds hz)

theorem local_continuous {a s : ℂ} (hk : IsClosed (badParameters F M))
    (hz : z ∉ badParameters F M) (hm : omittedPoint z a s ∉ M) :
    ContinuousAt (S.localU a) (z,s) :=
  (B.local_jet hk hz hm).fst

end SolvedPencil.FiberControl
end Levi.ConePencil
