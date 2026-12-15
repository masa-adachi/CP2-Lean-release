import Levi.SourceVolume
import Levi.Transfer
import Levi.BoxComparison

/-!
# Integrability on a projective flow-box overlap

Transfer the two planar energy terms to the Fubini–Study volume on an
open neighborhood of the chosen point, with the invariant set deleted.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric MeasureTheory Levi.FlowBox Levi.Reference

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {x : P} {i j : I} {K : Set P}

theorem Transition.local_budget (A : Transition B K i j x) (h : Presents F B)
    (hk : B.atlas.Witness K) (hl : DiskLifting B K) (hi : x ∈ (B.e i).source)
    (hj : x ∈ (B.e j).source) :
    ∃ W ∈ 𝓝 x, IsOpen W ∧ IntegrableOn (fun y => A.budget (B.t i y)) (W ∩ Kᶜ) fs := by
  obtain ⟨U,hu,ho,hs,C,hC⟩ := h.box_volume_upper hi
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (A.common_open.mem_nhds (A.center_mem hi hj))
  have hd := isCompact_closedBall ((B.e i) x).1 r
  have hv := isCompact_closedBall (B.t i x) r
  have he := transfer_energy (f := fun w => A.budget w.2) hk hi hu ho hs hC (closedBall_mem_nhds _ hr)
    (closedBall_mem_nhds _ hr) hd.measurableSet hv.measurableSet (A.energy_prod hk hl hv hsub hd)
  exact he

end Levi.CP2
