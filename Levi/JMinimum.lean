import Levi.JAngle

/-!
# Compact descent along local arcs

A nonnegative function A strictly decreases at all its positive values.
On its zero set a second function V has negative directional derivative
along the very same arcs. Compactness permits thickening the zero set
before minimizing V. Neither a global flow nor preservation of A = 0
is needed.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Filter Set Topology

private theorem compact_slice {X : Type*} [TopologicalSpace X] {C : Set X}
    (hc : IsCompact C) {g : X → ℝ} (hg : ContinuousOn g C) {s : Set ℝ} (hs : IsClosed s) :
    IsCompact (C ∩ g ⁻¹' s) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  rw [← Subtype.image_preimage_val]
  apply IsCompact.image _ continuous_subtype_val
  exact (hs.preimage (continuousOn_iff_continuous_restrict.mp hg)).isCompact

theorem compact_descent {X : Type*} [TopologicalSpace X] {C : Set X} (hc : IsCompact C)
    (hn : C.Nonempty) (A V L : X → ℝ) (ha : ContinuousOn A C) (hv : ContinuousOn V C)
    (hl : ContinuousOn L C) (hp : ∀ x ∈ C, 0 ≤ A x) (neg : ∀ x ∈ C, A x = 0 → L x < 0)
    (desc : ∀ x ∈ C, ∃ f : ℝ → X, f 0 = x ∧ ContinuousAt f 0 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ C) ∧ (0 < A x → ∀ᶠ t in 𝓝[>] (0:ℝ), A (f t) < A x) ∧
      HasDerivAt (fun t => V (f t)) (L x) 0) : False := by
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn ha
  have hx0 : A x = 0 := by
    refine (hp x hx).eq_or_lt.elim Eq.symm (fun hx' => False.elim ?_)
    obtain ⟨f,_,_,hin,hd,_⟩ := desc x hx
    obtain ⟨t,ht,ht'⟩ := (hin.and (hd hx')).exists
    exact not_le_of_gt ht' (hmin ht)
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C, A y ≤ δ → L y < 0 := by
    by_cases hb : (C ∩ L ⁻¹' Ici 0).Nonempty
    · obtain ⟨z,hz,hzmin⟩ := (compact_slice hc hl isClosed_Ici).exists_isMinOn hb
        (ha.mono inter_subset_left)
      have hzpos : 0 < A z := (hp z hz.1).lt_of_ne
        (fun he => not_le_of_gt (neg z hz.1 he.symm) hz.2)
      obtain ⟨δ,hδ,hδ'⟩ := exists_between hzpos
      refine ⟨δ,hδ,fun y hy hay => ?_⟩
      apply lt_of_not_ge
      intro hly
      exact not_le_of_gt (hay.trans_lt hδ') (hzmin ⟨hy,hly⟩)
    · refine ⟨1,one_pos,fun y hy _ => ?_⟩
      exact lt_of_not_ge (fun hly => hb ⟨y,hy,hly⟩)
  obtain ⟨δ,hδ,hgap⟩ := hgap
  obtain ⟨y,hy,hmin'⟩ := (compact_slice hc ha (isClosed_Iic (a := δ))).exists_isMinOn
    ⟨x,hx,show A x ≤ δ from hx0.le.trans hδ.le⟩ (hv.mono inter_subset_left)
  obtain ⟨f,h0,hf,hin,hd,hV⟩ := desc y hy.1
  have hneg := right_decrease hV (hgap y hy.1 hy.2)
  have hstay : ∀ᶠ t in 𝓝[>] (0:ℝ), A (f t) ≤ δ := by
    rcases (hp y hy.1).eq_or_lt with he|hpos
    · have ht : Tendsto f (𝓝[>] 0) (𝓝[C] y) := tendsto_nhdsWithin_iff.mpr
        ⟨h0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds, hin⟩
      exact (((ha y hy.1).tendsto.comp ht).eventually (gt_mem_nhds (he.symm.trans_lt hδ))).mono
        (fun _ h => h.le)
    · exact (hd hpos).mono (fun _ ht => ht.le.trans hy.2)
  obtain ⟨t,ht,ht',ht''⟩ := (hin.and (hstay.and hneg)).exists
  rw [h0] at ht''
  exact not_le_of_gt ht'' (hmin' ⟨ht,ht'⟩)

end Levi.CP2.Jouanolou
