import Levi.BoxSmooth
import Levi.TransverseChanges

/-!
# Pulling complement energies into a flow box

The transition to an affine chart has a holomorphic inverse. Its
Jacobian is therefore positive at the chosen center itself. A lower
bound on a neighborhood transfers integrability in projective volume
to integrability for product Lebesgue measure up to the deleted trace.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Metric Levi.FlowBox Levi.Reference Levi.Transverse

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- The derivative is injective in every direction of the box. -/
theorem Presents.inverse_box_injective (h : Presents F B) {i : I} {j : Fin 3} {z : PlanePair}
    (hz : z ∈ (B.e i).target) (hj : (B.e i).symm z ∈ (chart j).source) :
    Function.Injective (fderiv ℂ (chart j ∘ (B.e i).symm) z) := by
  let e := B.e i
  let f := chart j ∘ e.symm
  let g := e ∘ (chart j).symm
  have hf : DifferentiableAt ℂ f z := (h.box_analytic hz hj).differentiableAt
  have hg : DifferentiableAt ℂ g (f z) :=
    (h.forward_box_analytic (e.map_target hz) hj).differentiableAt
  have he : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz,
      (e.continuousAt_symm hz).preimage_mem_nhds ((chart j).open_source.mem_nhds hj)] with w hw hw'
    change e ((chart j).symm (chart j (e.symm w))) = w
    rw [(chart j).left_inv hw',e.right_inv hw]
  have hcomp := (hg.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hleft : Function.LeftInverse (fderiv ℂ g (f z)) (fderiv ℂ f z) := by
    intro v
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id _)) v
  exact hleft.injective

theorem Presents.boxJac_pos (h : Presents F B) {i : I} {j : Fin 3} {z : PlanePair}
    (hz : z ∈ (B.e i).target) (hj : (B.e i).symm z ∈ (chart j).source) :
    0 < boxJac (B.e i) j z := by
  apply h.boxJac_pos_of_leaf hz hj
  intro he
  have hn := h.inverse_box_injective hz hj (he.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hn)

/-- The open neighborhood and measure comparison depend on the
geometry alone, independently of the energy density. -/
theorem Presents.pull_comparison (h : Presents F B) (hk : B.atlas.Witness K)
    {x : P} {i : I} (hi : x ∈ (B.e i).source) :
    ∃ U ∈ 𝓝 (B.e i x), IsOpen U ∧ U ⊆ (B.e i).target ∧ ∃ C : ℝ, 0 < C ∧
      Measure.map (B.e i).symm (volume.restrict (U ∩ (Prod.snd ⁻¹' offTrace B K i))) ≤
        ENNReal.ofReal C • fs.restrict Kᶜ := by
  obtain ⟨j,hj⟩ := chart_cover x
  let e := B.e i
  let z := e x
  have hz : z ∈ e.target := e.map_source hi
  have hj' : e.symm z ∈ (chart j).source := by rwa [e.left_inv hi]
  have hp := h.boxJac_pos hz hj'
  let c := boxJac e j z / 2
  have hc : 0 < c := half_pos hp
  have ha : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ e.symm w ∈ (chart j).source ∧ c < boxJac e j w :=
    (e.open_target.eventually_mem hz).and
      (((e.continuousAt_symm hz).eventually ((chart j).open_source.eventually_mem hj')).and
        ((h.boxJac_cont hz hj').eventually (lt_mem_nhds (half_lt_self hp))))
  obtain ⟨U,hu,ho,hu'⟩ := _root_.mem_nhds_iff.mp ha
  refine ⟨U,ho.mem_nhds hu',ho,fun _ hw => (hu hw).1,c⁻¹,inv_pos.mpr hc,?_⟩
  have hm := ho.measurableSet.inter
    ((transverse_open_of_witness hk i).preimage continuous_snd).measurableSet
  refine h.box_volume_lower (j := j) hm (fun _ hw => (hu hw.1).1)
    (fun _ hw => (hu hw.1).2.1) ?_ hc (fun _ hw => (hu hw.1).2.2.le)
  intro w hw
  have ht := (hu hw.1).1
  apply (offTrace_iff hk.saturated (e.map_target ht)).mp
  rw [show B.t i (e.symm w) = w.2 from congrArg Prod.snd (e.right_inv ht)]
  exact hw.2

theorem Presents.pull_integrable (h : Presents F B) (hk : B.atlas.Witness K)
    {f : P → ℝ} (hf : IntegrableOn f Kᶜ fs) {x : P} {i : I} (hi : x ∈ (B.e i).source) :
    ∃ U ∈ 𝓝 (B.e i x), IsOpen U ∧ U ⊆ (B.e i).target ∧
      IntegrableOn (fun z => f ((B.e i).symm z)) (U ∩ (Prod.snd ⁻¹' offTrace B K i)) volume := by
  obtain ⟨U,hu,ho,hs,C,_,hc⟩ := h.pull_comparison hk hi
  have hm := ho.measurableSet.inter
    ((transverse_open_of_witness hk i).preimage continuous_snd).measurableSet
  have hg := (hf.integrable.smul_measure (ENNReal.ofReal_ne_top (r := C))).mono_measure hc
  exact ⟨U,hu,ho,hs,hg.comp_aemeasurable
    (((B.e i).continuousOn_symm.mono (fun _ hw => hs hw.1)).aemeasurable hm)⟩

end Levi.CP2
