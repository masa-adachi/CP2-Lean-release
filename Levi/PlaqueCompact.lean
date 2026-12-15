import Levi.ProjectivePlaque

/-!
# Plaque estimates on every smaller box

The estimates near the deleted set are local in each flow box. At
all other points the integrands are continuous. Compact induction
combines the two types of neighborhoods, preserving the bounds for
all constant real plaque directions on a common compact set.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque

private def plaqueBounds (Ω : Set ℂ) (q : PlanePair → ℝ) (V : Set PlanePair) : Prop :=
  FirstEnergy Ω V q ∧ ∀ v : PlanePair, v.2 = 0 → SecondEnergy Ω V q v

private theorem plaqueBounds_mono {Ω : Set ℂ} {q : PlanePair → ℝ} {S T : Set PlanePair}
    (hs : S ⊆ T) (h : plaqueBounds Ω q T) : plaqueBounds Ω q S := by
  have hd : domain Ω S ⊆ domain Ω T := fun _ hx => ⟨hs hx.1,hx.2⟩
  refine ⟨h.1.mono hs,fun v hv => ?_⟩
  exact ⟨(h.2 v hv).1.mono_set hd,(h.2 v hv).2.mono_set hd⟩

private theorem plaqueBounds_union {Ω : Set ℂ} {q : PlanePair → ℝ} {S T : Set PlanePair}
    (h : plaqueBounds Ω q S) (k : plaqueBounds Ω q T) : plaqueBounds Ω q (S ∪ T) := by
  have hd : domain Ω (S ∪ T) = domain Ω S ∪ domain Ω T := union_inter_distrib_right _ _ _
  obtain ⟨⟨hg,hp,M,hm⟩,hs⟩ := h
  obtain ⟨⟨kg,kp,N,hn⟩,ht⟩ := k
  constructor
  · rw [FirstEnergy,hd]
    refine ⟨hg.union kg,hp.union kp,max M N,?_⟩
    rintro z (hz | hz)
    · exact (hm z hz).trans (le_max_left _ _)
    · exact (hn z hz).trans (le_max_right _ _)
  · intro v hv
    rw [SecondEnergy,hd]
    exact ⟨(hs v hv).1.union (ht v hv).1,(hs v hv).2.union (ht v hv).2⟩

private theorem plaqueBounds_smooth {Ω : Set ℂ} {q : PlanePair → ℝ} {U V : Set PlanePair}
    (ho : IsOpen U) (hs : ContDiffOn ℝ 2 q U) (hd : ContinuousOn (densityOn Ω) U)
    (hc : IsCompact V) (ht : V ⊆ U) : plaqueBounds Ω q V := by
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ q) U := hs.fderiv_of_isOpen ho (by norm_num)
  have hm : domain Ω V ⊆ V := inter_subset_left
  constructor
  · obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hs.continuousOn.mono ht)
    refine ⟨(((h₁.continuousOn.norm.pow 2).mono ht).integrableOn_compact hc).mono_set hm,
      ((((hd.smul hs.continuousOn).norm.pow 2).mono ht).integrableOn_compact hc).mono_set hm,
      M,fun z hz => ?_⟩
    simpa only [Real.norm_eq_abs] using hM z (hm hz)
  · intro v _
    have h₂ : ContDiffOn ℝ 1 (fun z => fderiv ℝ q z v) U := h₁.clm_apply contDiffOn_const
    have h₃ := (h₂.fderiv_of_isOpen (m := 0) ho (by norm_num)).continuousOn
    exact ⟨(((h₃.norm.pow 2).mono ht).integrableOn_compact hc).mono_set hm,
      ((((hd.smul h₂.continuousOn).norm.pow 2).mono ht).integrableOn_compact hc).mono_set hm⟩

/-- The estimates of (5.1) and (5.3) on every compact subbox of an adapted box. -/
theorem BoxEnergy.compact {I : Type*} {B : Boxes P I} {K : Set P} {q : I → PlanePair → ℝ}
    (h : BoxEnergy B K q) (hk : B.atlas.Witness K) (i : I)
    (hs : ContDiffOn ℝ 2 (q i) ((B.e i).target ∩ (Prod.snd ⁻¹' offTrace B K i)))
    {V : Set PlanePair} (hc : IsCompact V) (ht : V ⊆ (B.e i).target) :
    FirstEnergy (offTrace B K i) V (q i) ∧
      ∀ v : PlanePair, v.2 = 0 → SecondEnergy (offTrace B K i) V (q i) v := by
  apply hc.induction_on (p := plaqueBounds (offTrace B K i) (q i)) ?_
    (fun _ _ => plaqueBounds_mono) (fun _ _ => plaqueBounds_union)
  · intro z hz
    have hi := (B.e i).map_target (ht hz)
    by_cases hkz : (B.e i).symm z ∈ K
    · obtain ⟨U,hu,_,_,h₁,h₂⟩ := h _ hkz i hi
      rw [(B.e i).right_inv (ht hz)] at hu
      exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,h₁,h₂⟩
    let D := domain (offTrace B K i) (B.e i).target
    have ho : IsOpen D := open_domain (transverse_open_of_witness hk i) (B.e i).open_target
    have hz' : z ∈ D := by
      refine ⟨ht hz,?_⟩
      have he : B.t i ((B.e i).symm z) = z.2 := congrArg Prod.snd ((B.e i).right_inv (ht hz))
      change z.2 ∈ offTrace B K i
      exact he ▸ (offTrace_iff hk.saturated hi).mpr hkz
    have hd : ContinuousOn (densityOn (offTrace B K i)) D := fun y hy =>
      (((disk_lifting hk i y.2 hy.2).smooth_density.continuousAt).comp
        (f := Prod.snd) continuousAt_snd).continuousWithinAt
    obtain ⟨U,⟨hu,hc'⟩,hu'⟩ := (compact_basis_nhds _).mem_iff.mp (ho.mem_nhds hz')
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,plaqueBounds_smooth ho hs hd hc' hu'⟩
  · simp [plaqueBounds,FirstEnergy,SecondEnergy,domain]

end Levi.CP2
