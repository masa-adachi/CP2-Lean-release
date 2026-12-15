import Levi.ManuscriptA
import Levi.LowerBarrier

/-!
# Transverse accumulation implies a nonintegrable source

Use the standard smooth structure on the projective plane. The comparison of
the source and volume in the flow box is explicit. Neither a negligible
boundary nor a smooth distance to K is assumed.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Reference
open scoped ContDiff Manifold

instance : ChartedSpace (ℂ × ℂ) P where
  atlas := range chart
  chartAt p := chart (chart_cover p).choose
  mem_chart_source p := (chart_cover p).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ P := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z ⟨⟨hz,hz'⟩,_⟩
  change z ∈ (chart i).target at hz
  have h := chart_transition i j ((chart i).symm z) ((chart i).map_target hz) hz'
  rw [(chart i).right_inv hz] at h
  exact (h.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

variable {I : Type*} {B : Boxes P I} {K : Set P} {Q : P → ℝ}
local notation "𝔻" => ball (0 : ℂ) 1

/-- Two local comparisons on a smaller product in the given box.
The volume comparison is a bound on the Jacobian of the coordinates.
The second inequality follows in the manuscript from (3.2)–(3.4). -/
structure SourceBox (B : Boxes P I) (K : Set P) (Q : P → ℝ) (i : I) (p : ℂ) where
  V : Set ℂ
  A : Set ℂ
  near : V ∈ 𝓝 p
  sub : V ⊆ 𝔻
  meas : MeasurableSet V
  leaf : A ⊆ 𝔻
  measA : MeasurableSet A
  pos : 0 < volume A
  c : ℝ
  C : ℝ
  hc : 0 < c
  jacobian : Measure.map (B.e i).symm (volume.restrict (A ×ˢ (V \ B.atlas.trace K i))) ≤
    ENNReal.ofReal C • fs.restrict Kᶜ
  comparison : ∀ z ∈ A ×ˢ (V \ B.atlas.trace K i),
    c * diskDensity (𝔻 \ B.atlas.trace K i) z.2 ^ 2 ≤ Q ((B.e i).symm z)

/-- The local-to-global conclusion of Lemma 4.1 for the CP² measure. -/
theorem source_not_integrable (h : B.atlas.Witness K)
    (hb : ∀ i, ∀ p ∈ B.atlas.trace K i, Nonempty (SourceBox B K Q i p)) :
    ¬ IntegrableOn Q Kᶜ fs := by
  obtain ⟨x,hx,i,hi,ha⟩ := h.accumulation
  let p := B.atlas.coord i x
  have hp : p ∈ B.atlas.trace K i := ⟨x,⟨hi,hx⟩,rfl⟩
  obtain ⟨A⟩ := hb i p hp
  have hd : p ∈ 𝔻 := by rw [← trace_disk B i]; exact ⟨x,⟨hi,mem_univ _⟩,rfl⟩
  have hr : 𝔻 ⊆ ball p 2 := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z 0 p).trans_lt (by
      rw [dist_comm (0:ℂ) p]
      linarith [mem_ball.mp hd,mem_ball.mp hz]))
  have hdv := transverse_open_of_witness h i
  have hinfty := infinite_area_product hdv hp ha
    (B.atlas.trace_empty_interior h.saturated h.empty_interior i) hr A.near A.sub
    A.meas A.measA A.pos A.hc (Q := Q ∘ (B.e i).symm) A.comparison
  have hsub : A.A ×ˢ (A.V \ B.atlas.trace K i) ⊆ (B.e i).target := by
    rw [B.target]
    exact fun _ hz => ⟨A.leaf hz.1,A.sub hz.2.1⟩
  have hm : MeasurableSet (A.V \ B.atlas.trace K i) := by
    rw [show A.V \ B.atlas.trace K i = A.V ∩ (𝔻 \ B.atlas.trace K i) by
      ext z
      exact ⟨fun h => ⟨h.1,A.sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩]
    exact A.meas.inter hdv.measurableSet
  intro hu
  have h₁ := (hu.integrable.smul_measure (ENNReal.ofReal_ne_top (r := A.C))).mono_measure A.jacobian
  have h₂ := h₁.comp_aemeasurable
    (((B.e i).continuousOn_symm.mono hsub).aemeasurable (A.measA.prod hm))
  have h₃ := h₂.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h₃
  have he := lintegral_mono (μ := volume.restrict (A.A ×ˢ (A.V \ B.atlas.trace K i)))
    (f := fun x => ENNReal.ofReal ((Q ∘ (B.e i).symm) x))
    (fun x => ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [hinfty] at he
  exact (not_lt_of_ge he) (by simpa only [Real.norm_eq_abs] using h₃)

end Levi.CP2
