import Levi.Source
import Levi.TransverseChanges

/-!
# Local integrability in flow box coordinates

A local upper bound on the pushforward of projective volume transfers
the energy on a measurable product, with the trace deleted, back to
an open neighborhood intersected with the complement of K.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference

/-- Transfer an integrable energy density from a product in a box to CP². -/
theorem transfer_energy {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I}
    (hk : B.atlas.Witness K) (hi : x ∈ (B.e i).source)
    {U : Set P} (hu : U ∈ 𝓝 x) (ho : IsOpen U) (hs : U ⊆ (B.e i).source)
    {C : ℝ} (hC : Measure.map (B.e i) (fs.restrict U) ≤ ENNReal.ofReal C • volume)
    {A V : Set ℂ} (ha : A ∈ 𝓝 ((B.e i) x).1) (hv : V ∈ 𝓝 (B.t i x))
    (hA : MeasurableSet A) (hV : MeasurableSet V) {f : ℂ × ℂ → ℝ}
    (hf : IntegrableOn f (A ×ˢ (V ∩ offTrace B K i)) volume) :
    ∃ W ∈ 𝓝 x, IsOpen W ∧ IntegrableOn (fun y => f (B.e i y)) (W ∩ Kᶜ) fs := by
  have hm := hA.prod (hV.inter (transverse_open_of_witness hk i).measurableSet)
  have h₁ := ((hf.integrable_indicator hm).smul_measure
    (ENNReal.ofReal_ne_top (r := C))).mono_measure hC
  have h₂ : IntegrableOn (((A ×ˢ (V ∩ offTrace B K i)).indicator f) ∘ (B.e i)) U fs :=
    h₁.comp_aemeasurable (((B.e i).continuousOn.mono hs).aemeasurable ho.measurableSet)
  have hc := (B.e i).continuousAt hi
  have hp : U ∩ (B.e i) ⁻¹' (A ×ˢ V) ∈ 𝓝 x :=
    inter_mem hu (hc.preimage_mem_nhds (prod_mem_nhds ha hv))
  obtain ⟨W,hw,hwo,hx⟩ := mem_nhds_iff.mp hp
  refine ⟨W,hwo.mem_nhds hx,hwo,?_⟩
  have hsub : W ∩ Kᶜ ⊆ U := fun _ hy => (hw hy.1).1
  apply (h₂.mono_set hsub).congr_fun _ (hwo.measurableSet.inter
    hk.compact.isClosed.isOpen_compl.measurableSet)
  intro y hy
  have hprod : B.e i y ∈ A ×ˢ V := (hw hy.1).2
  exact indicator_of_mem (show B.e i y ∈ A ×ˢ (V ∩ offTrace B K i) from
    ⟨hprod.1,hprod.2,(offTrace_iff hk.saturated (hs (hsub hy))).mpr hy.2⟩) f

end Levi.CP2
