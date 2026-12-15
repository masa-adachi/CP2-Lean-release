import Levi.LogModel
import Levi.BoxGluedEnergy
import Levi.BoxSmooth

/-!
# Energy and derivative limits for the actual logarithmic error

A logarithmic model agrees with the weighted chart expression only as a germ
outside the deleted locus. On a smaller product of compact neighborhoods this
agreement holds on a full neighborhood of each point off the trace, so that it
identifies both functions and their derivatives.
-/
noncomputable section
namespace Levi.CP2.LogModel
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}
  {x : P} {i : I} {v : P → ℝ} (A : LogModel B K x i v)

def chartWeights (l : Fin A.m) (z : ℂ × ℂ) := A.w l ((B.e i).symm z)

theorem chartWeights_smooth (h : Presents F B) (hi : x ∈ (B.e i).source) (l : Fin A.m) :
    ContDiffAt ℝ 1 (A.chartWeights l) (B.e i x) :=
  h.weight_smooth hi (A.smooth l)

theorem chart_eq (hk : B.atlas.Witness K) (hi : x ∈ (B.e i).source) :
    ∀ᶠ p in 𝓝 (B.e i x), p.2 ∈ offTrace B K i →
      (fun z => v ((B.e i).symm z)) =ᶠ[𝓝 p] Transition.correction A.T A.chartWeights := by
  have ht := (B.e i).map_source hi
  have hu := ((B.e i).continuousAt_symm ht).tendsto
  rw [(B.e i).left_inv hi] at hu
  obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp (hu.eventually (eventually_nhdsWithin_iff.mp A.formula))
  have he := (B.e i).open_target
  filter_upwards [ho.mem_nhds hx,he.mem_nhds ht] with p hp hp' hs
  filter_upwards [ho.mem_nhds hp,he.mem_nhds hp',
    continuousAt_snd.preimage_mem_nhds ((transverse_open_of_witness hk i).mem_nhds hs)]
      with z hz hz' hs'
  have hcoord : B.t i ((B.e i).symm z) = z.2 :=
    congrArg Prod.snd ((B.e i).right_inv hz')
  have hoff : (B.e i).symm z ∈ Kᶜ := (offTrace_iff hk.saturated ((B.e i).map_target hz')).mp
    (by rw [hcoord]; exact hs')
  rw [hU z hz hoff,hcoord]
  rfl

include A

theorem energy (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto v (𝓝[Kᶜ] x) (𝓝 0) ∧
      ∃ D ∈ 𝓝 (B.e i x).1, ∃ V ∈ 𝓝 (B.t i x),
        IsCompact D ∧ IsCompact V ∧ D ×ˢ V ⊆ (B.e i).target ∧
        IntegrableOn (fun p => ‖fderiv ℝ (fun z => v ((B.e i).symm z)) p‖ ^ 2 +
          (diskDensity (offTrace B K i) p.2 * v ((B.e i).symm p)) ^ 2)
          (D ×ˢ (V ∩ offTrace B K i)) volume := by
  have hw := A.chartWeights_smooth h hi
  constructor
  · apply (Transition.correction_zero A.T hk hx hi A.src
      (fun l => (hw l).continuousAt)).congr'
    filter_upwards [A.formula,mem_nhdsWithin_of_mem_nhds
      ((B.e i).open_source.mem_nhds hi)] with y hy hy'
    simp only [Transition.correction,overlapSum,chartWeights,(B.e i).left_inv hy']
    exact hy.symm
  obtain ⟨D₀,hd,V₀,hv,_,_,ht,_,he⟩ := Transition.local_correction_energy A.T hk hl hi A.src hw
  obtain ⟨u,hu,s,hs,hsub⟩ := mem_nhds_prod_iff.mp (show
    {p : ℂ × ℂ | p.2 ∈ offTrace B K i →
      (fun z => v ((B.e i).symm z)) =ᶠ[𝓝 p] Transition.correction A.T A.chartWeights}
        ∈ 𝓝 (B.e i x) from A.chart_eq hk hi)
  obtain ⟨D,⟨hd',hD⟩,hdD⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem hd hu)
  obtain ⟨V,⟨hv',hV⟩,hvV⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem hv hs)
  have hp : D ×ˢ V ⊆ D₀ ×ˢ V₀ := fun _ hz => ⟨(hdD hz.1).1,(hvV hz.2).1⟩
  have hm := hD.measurableSet.prod
    (hV.measurableSet.inter (transverse_open_of_witness hk i).measurableSet)
  have hin : D ×ˢ (V ∩ offTrace B K i) ⊆ D₀ ×ˢ (V₀ ∩ offTrace B K i) :=
    fun _ hz => ⟨(hdD hz.1).1,(hvV hz.2.1).1,hz.2.2⟩
  refine ⟨D,hd',V,hv',hD,hV,hp.trans ht,(he.mono_set hin).congr_fun ?_ hm⟩
  intro p hp
  have hg := @hsub p ⟨(hdD hp.1).2,(hvV hp.2.1).2⟩ hp.2.2
  dsimp only
  rw [← hg.fderiv_eq (𝕜:=ℝ),← hg.eq_of_nhds]

theorem chart_eq_along (hk : B.atlas.Witness K) (hi : x ∈ (B.e i).source) :
    ∀ᶠ y in 𝓝[Kᶜ] x, (fun z => v ((B.e i).symm z)) =ᶠ[𝓝 (B.e i y)]
      Transition.correction A.T A.chartWeights := by
  have he : Tendsto (B.e i) (𝓝[Kᶜ] x) (𝓝 (B.e i x)) :=
    ((B.e i).continuousAt hi).continuousWithinAt
  filter_upwards [he.eventually (A.chart_eq hk hi),
    (offTrace_tendsto hk.saturated hi).eventually eventually_mem_nhdsWithin] with y hy ht
  exact hy ht

/-- Unnormalized derivative along the plaques. -/
theorem leaf_zero (h : Presents F B) (hk : B.atlas.Witness K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => fderiv ℝ (fun z => v ((B.e i).symm (z,B.t i y))) (B.e i y).1)
      (𝓝[Kᶜ] x) (𝓝 0) := by
  apply (Transition.correction_leaf_zero A.T hk hx hi A.src (A.chartWeights_smooth h hi)).congr'
  filter_upwards [A.chart_eq_along hk hi] with y hy
  have ht : Tendsto (fun z => (z,B.t i y)) (𝓝 (B.e i y).1) (𝓝 (B.e i y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact ((hy.comp_tendsto ht).fderiv_eq (𝕜:=ℝ)).symm

/-- Full chart derivative relative to the transverse density. -/
theorem gradient_zero (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => ‖fderiv ℝ (fun z => v ((B.e i).symm z)) (B.e i y)‖ /
      diskDensity (offTrace B K i) (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) := by
  apply (Transition.correction_gradient_zero A.T hk hl hx hi A.src
    (A.chartWeights_smooth h hi)).congr'
  filter_upwards [A.chart_eq_along hk hi] with y hy
  rw [hy.fderiv_eq (𝕜:=ℝ)]

end Levi.CP2.LogModel
