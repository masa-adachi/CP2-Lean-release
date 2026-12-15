import Levi.BoxEnergyTransfer
import Levi.DeletedInterior

/-!
# From integrability in flow boxes to global integrability in projective volume

At each point of the compact deleted set it suffices to use one chart
and any neighborhood of the corresponding point in the product. This
allows the neighborhood to depend on the point and the integrand.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Transverse.Plaque

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}
    {V : Type*} [NormedAddCommGroup V] {g : P → V}

/-- Restrict the product neighborhood to an open set before applying
the upper bound on the volume density. -/
theorem Presents.push_integrable (h : Presents F B) (hk : B.atlas.Witness K)
    {x : P} {i : I} (hi : x ∈ (B.e i).source) {U : Set PlanePair}
    (hu : U ∈ 𝓝 (B.e i x))
    (hf : IntegrableOn (g ∘ (B.e i).symm) (domain (offTrace B K i) U) volume) :
    ∃ W ∈ 𝓝 x, IsOpen W ∧ IntegrableOn g (W ∩ Kᶜ) fs := by
  obtain ⟨A,ha,ho,hs,C,hc⟩ := h.box_volume_upper hi
  obtain ⟨U',hu',ho',he⟩ := mem_nhds_iff.mp hu
  have hm := (open_domain (transverse_open_of_witness hk i) ho').measurableSet
  have hsub : domain (offTrace B K i) U' ⊆ domain (offTrace B K i) U :=
    fun _ hz => ⟨hu' hz.1,hz.2⟩
  have h₁ := (((hf.mono_set hsub).integrable_indicator hm).smul_measure
    (ENNReal.ofReal_ne_top (r := C))).mono_measure hc
  have h₂ : IntegrableOn
      (((domain (offTrace B K i) U').indicator (g ∘ (B.e i).symm)) ∘ (B.e i)) A fs :=
    h₁.comp_aemeasurable (((B.e i).continuousOn.mono hs).aemeasurable ho.measurableSet)
  have hw := inter_mem ha (((B.e i).continuousAt hi).preimage_mem_nhds (ho'.mem_nhds he))
  obtain ⟨W,hw',hwo,hx⟩ := mem_nhds_iff.mp hw
  refine ⟨W,hwo.mem_nhds hx,hwo,?_⟩
  have hW : W ∩ Kᶜ ⊆ A := fun _ hy => (hw' hy.1).1
  apply (h₂.mono_set hW).congr_fun _
    (hwo.measurableSet.inter hk.compact.isClosed.measurableSet.compl)
  intro y hy
  have hyi := hs (hW hy)
  have hmem : B.e i y ∈ domain (offTrace B K i) U' :=
    ⟨(hw' hy.1).2,(offTrace_iff hk.saturated hyi).mpr hy.2⟩
  rw [Function.comp_apply,indicator_of_mem hmem,Function.comp_apply,(B.e i).left_inv hyi]

/-- The complement has full local integrability away from the deleted
set by continuity. The local chart tests at the deleted set then give
global integrability by compactness of the entire projective plane. -/
theorem Presents.global_integrable (h : Presents F B) (hk : B.atlas.Witness K)
    (hg : ContinuousOn g Kᶜ)
    (hlocal : ∀ x ∈ K, ∃ i, x ∈ (B.e i).source ∧ ∃ U ∈ 𝓝 (B.e i x),
      IntegrableOn (g ∘ (B.e i).symm) (domain (offTrace B K i) U) volume) :
    IntegrableOn g Kᶜ fs := by
  have hl : LocallyIntegrable g (fs.restrict Kᶜ) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨i,hi,U,hu,hf⟩ := hlocal x hx
      obtain ⟨W,hw,ho,hW⟩ := h.push_integrable hk hi hu hf
      refine ⟨W,hw,?_⟩
      rwa [IntegrableOn,Measure.restrict_restrict ho.measurableSet]
    · rw [← hk.compact.isClosed.isOpen_compl.nhdsWithin_eq (show x ∈ Kᶜ from hx)]
      exact hg.integrableAt_nhdsWithin hk.compact.isClosed.measurableSet.compl hx
  exact integrableOn_univ.mp (hl.integrableOn_isCompact isCompact_univ)

theorem Presents.global_integrable_iff (h : Presents F B) (hk : B.atlas.Witness K)
    {f : P → ℝ} (hf : ContinuousOn f Kᶜ) :
    IntegrableOn f Kᶜ fs ↔ ∀ x ∈ K, ∃ i, x ∈ (B.e i).source ∧ ∃ U ∈ 𝓝 (B.e i x),
      IntegrableOn (f ∘ (B.e i).symm) (domain (offTrace B K i) U) volume := by
  refine ⟨fun hI _ hx => ?_,h.global_integrable hk hf⟩
  obtain ⟨i,hi⟩ := hk.regular hx
  obtain ⟨U,hu,_,_,hU⟩ := h.pull_integrable hk hI hi
  exact ⟨i,hi,U,hu,hU⟩

end Levi.CP2
