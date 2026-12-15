import Levi.FSBackground
import Levi.CofactorDrift
import Levi.CofactorInverse
import Levi.CofactorFlux
import Levi.CofactorLap
import Levi.CofactorSmooth
import Levi.LocalBoxEnergy

/-!
# Fubini–Study divergence formula in arbitrary holomorphic flow boxes

The density and the symbol are made from the same local lift H of the
inverse chart. The cofactor drift cancels before any integration by parts.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped ContDiff Manifold
variable {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d} {i : I} {z : Pair} {v : Vec}

theorem lift_exists (h : Presents F B) (hz : z ∈ (B.e i).target) :
    ∃ (U : Set Pair) (H : Pair → Vec), LiftOn (B.e i) U H ∧ z ∈ U := by
  obtain ⟨k,hk⟩ := chart_cover ((B.e i).symm z)
  refine ⟨(B.e i).target ∩ (B.e i).symm ⁻¹' (chart k).source,
    rep k ∘ (chart k ∘ (B.e i).symm), ⟨?_,inter_subset_left,?_⟩,hz,hk⟩
  · exact (B.e i).continuousOn_symm.isOpen_inter_preimage (B.e i).open_target
      (chart k).open_source
  · intro w hw
    exact ⟨(rep_analytic k _).comp (h.box_analytic hw.1 hw.2),rep_ne k _,
      (point_eq (rep_ne k _)).trans ((chart k).left_inv hw.2)⟩

theorem analytic_box (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    AnalyticAt ℂ (B.e i ∘ point) v := by
  obtain ⟨k,hk⟩ := chart_cover (point v)
  apply ((h.forward_box_analytic hi hk).comp (f := chart k ∘ point) (chart_point hv hk)).congr
  filter_upwards [(continuousAt_point hv).preimage_mem_nhds ((chart k).open_source.mem_nhds hk)]
    with w hw
  simp only [Function.comp_apply,(chart k).left_inv (show point w ∈ (chart k).source from hw)]

theorem divergence (h : Presents F B) : LocalDivergence (background h) := by
  intro i z hz
  obtain ⟨U,H,L,hz'⟩ := lift_exists h hz
  have ana (x) (hx : x ∈ U) := analytic_box (i := i) h (L.2.2 x hx).2.1
    (by rw [(L.2.2 x hx).2.2]; exact (B.e i).map_target (L.2.1 hx))
  have volsm (x) (hx : x ∈ U) := volumeW_smooth (L.2.2 x hx).1 (L.2.2 x hx).2.1
  have pull (x) (hx : x ∈ U) (f : P → ℝ) (hf : SmoothScalarAt f ((B.e i).symm x)) :
      ContDiffAt ℝ ∞ (f ∘ (B.e i).symm) x := by
    have hh := h.weight_pull_box ((B.e i).map_target (L.2.1 hx)) hf
    rw [(B.e i).right_inv (L.2.1 hx)] at hh
    exact hh
  refine ⟨U,pairBasis,symbol H,volumeW H,L.1,hz',L.2.1,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact ((symbol_smooth (L.2.2 x hx).1 (L.2.2 x hx).2.1).of_le (by simp)).contDiffWithinAt
  · intro x hx
    exact (((volsm x hx).mul (pull x hx _
      (trans_smooth h ((B.e i).map_target (L.2.1 hx))))).of_le (by simp)).contDiffWithinAt
  · exact fun x hx => symbol_pos L hx (ana x hx)
  · exact fun x hx => (volsm x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact div_pos (pow_pos (norm_pos_iff.mpr (delta_ne L hx (ana x hx))) _)
      (pow_pos (weight_pos (L.2.2 x hx).2.1) _)
  · intro x hx f hf
    obtain ⟨ha,hn,he⟩ := L.2.2 x hx
    have hl := smooth_lift (f := f) hn (by rwa [he])
    have hval : lap f ((B.e i).symm x) = lapAt f (H x) := by
      rw [← he]
      exact lapAt_eq f hn (hl.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    have hp := pull x hx f hf
    exact (div_symbol ha hn (cof_analytic ha) (drift_cancel ha hn) hp).trans
      ((weighted_lap L hx (ana x hx) hp (cof_image L hx (ana x hx))).symm.trans
        (congrArg (fun a => volumeW H x * a) hval.symm))

end Levi.CP2.ConeMetric
