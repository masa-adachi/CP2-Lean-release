import Levi.ProjectiveBarriers

/-!
# Integrability of the forcing term on the open complement

Inside the complement the forcing term is continuous. At points of
the deleted set we use local integrable bounds, taking neighborhoods
for the measure restricted to the complement. Compactness of CP² then
gives global integrability with no assumption on the volume of K.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.Reference

/-- Local upper bounds for the square of the weighted discrepancy suffice
for the integrability assertion in `Initial`. -/
theorem integrable_forcing_of_local {K : Set P} {Q E : P → ℝ}
    (hc : IsClosed K) (hq : ContinuousOn Q Kᶜ) (he : ContinuousOn E Kᶜ)
    (hn : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hl : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ g : P → ℝ, IntegrableOn g (W ∩ Kᶜ) fs ∧
      ∀ y ∈ W ∩ Kᶜ, ((Q y - E y) / Real.sqrt (1 + E y))^2 ≤ g y) :
    IntegrableOn (fun x => ((Q x - E x) / Real.sqrt (1 + E x))^2) Kᶜ fs := by
  let F := fun x => ((Q x - E x) / Real.sqrt (1 + E x))^2
  have hF : ContinuousOn F Kᶜ := by
    apply ContinuousOn.pow
    apply (hq.sub he).div (continuousOn_const.add he).sqrt
    exact fun x hx => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (hn x hx))).ne'
  have hm := hc.measurableSet.compl
  have hlocal : LocallyIntegrable F (fs.restrict Kᶜ) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨W,hw,g,hg,hbound⟩ := hl x hx
      obtain ⟨U,hu,ho,hxU⟩ := mem_nhds_iff.mp hw
      refine ⟨U,ho.mem_nhds hxU,?_⟩
      rw [IntegrableOn,Measure.restrict_restrict ho.measurableSet]
      have hsub : U ∩ Kᶜ ⊆ W ∩ Kᶜ := inter_subset_inter_left _ hu
      have hu' := ho.measurableSet.inter hm
      apply (hg.mono_set hsub).integrable.mono'
        ((hF.mono inter_subset_right).aestronglyMeasurable hu')
      filter_upwards [ae_restrict_mem hu'] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F y from sq_nonneg _)]
      exact hbound _ (hsub hy)
    · rw [← hc.isOpen_compl.nhdsWithin_eq (show x ∈ Kᶜ from hx)]
      exact hF.integrableAt_nhdsWithin hm hx
  exact integrableOn_univ.mp (hlocal.integrableOn_isCompact isCompact_univ)

/-- Finitely many local estimates hold on a common neighborhood. -/
theorem combine_integrals {x : P} {K : Set P} {n : ℕ} {g : Fin n → P → ℝ}
    (hg : ∀ j, ∃ W ∈ 𝓝 x, IsOpen W ∧ IntegrableOn (g j) (W ∩ Kᶜ) fs) :
    ∃ W ∈ 𝓝 x, IntegrableOn (fun y => ∑ j, g j y) (W ∩ Kᶜ) fs := by
  choose U hu _ hi using hg
  refine ⟨⋂ j, U j, Filter.iInter_mem.mpr hu,?_⟩
  apply integrable_finset_sum
  intro j _
  exact (hi j).mono_set (fun _ hy => ⟨mem_iInter.mp hy.1 j,hy.2⟩)

end Levi.CP2
