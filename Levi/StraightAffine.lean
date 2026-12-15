import Levi.StraightDefs

/-!
# Analytic straightening in an affine plane

The initial data for the flow are a line transverse to the vector field.
The time and initial-data derivatives form a basis at the origin. The
analytic inverse function theorem gives a local coordinate system, which
we restrict and rescale to have exactly the unit bidisk as target.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology

private theorem transverse_axis {a : PlanePair} (ha : a ≠ 0) :
    ∃ e : PlanePair, ∀ s t : ℂ, s • a + t • e = 0 → s = 0 ∧ t = 0 := by
  by_cases h : a.1 = 0
  · have hn : a.2 ≠ 0 := fun h' => ha (Prod.ext h h')
    refine ⟨(1,0),fun s t ht => ?_⟩
    have h₂ : s * a.2 = 0 := by simpa using congrArg Prod.snd ht
    have hs := (mul_eq_zero.mp h₂).resolve_right hn
    exact ⟨hs,by simpa [hs] using congrArg Prod.fst ht⟩
  · refine ⟨(0,1),fun s t ht => ?_⟩
    have h₁ : s * a.1 = 0 := by simpa using congrArg Prod.fst ht
    have hs := (mul_eq_zero.mp h₁).resolve_right h
    exact ⟨hs,by simpa [hs] using congrArg Prod.snd ht⟩

variable {f : PlanePair → PlanePair} {x : PlanePair}

private theorem flow_inverse (hn : f x ≠ 0) (hf : ∀ e, FlowAt f x e) :
    ∃ H : PartialHomeomorph PlanePair PlanePair, H 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : PlanePair), z ∈ H.source ∧ AnalyticAt ℂ (⇑H) z ∧
        AnalyticAt ℂ (⇑H.symm) (H z) ∧ fderiv ℂ H z (1,0) = f (H z) := by
  obtain ⟨e,he⟩ := transverse_axis hn
  obtain ⟨G,hG,h₀,hfG⟩ := hf e
  have h0 : G 0 = x := by
    simpa only [zero_smul,add_zero] using h₀.self_of_nhds
  have htime : fderiv ℂ G 0 (1,0) = f x := hfG.self_of_nhds.trans (congrArg f h0)
  have haxis : HasDerivAt (fun t : ℂ => ((0,t) : PlanePair)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hline : HasDerivAt (fun t : ℂ => x + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const e).const_add x
  have hinit : fderiv ℂ G 0 (0,1) = e :=
    (hG.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 haxis rfl).unique
      (hline.congr_of_eventuallyEq h₀)
  have hker (w : PlanePair) (hw : fderiv ℂ G 0 w = 0) : w = 0 := by
    have hw' : w.1 • ((1,0) : PlanePair) + w.2 • ((0,1) : PlanePair) = w := by simp
    have h := congrArg (fderiv ℂ G 0) hw'
    rw [map_add,map_smul,map_smul,htime,hinit,hw] at h
    exact Prod.ext (he _ _ h).1 (he _ _ h).2
  have hi : Function.Injective (fderiv ℂ G 0).toLinearMap := by
    intro p q hpq
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr hpq))
  let L := (LinearEquiv.ofBijective (fderiv ℂ G 0).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt G (L : PlanePair →L[ℂ] PlanePair) 0 := hG.hasStrictFDerivAt
  let H := hs.toPartialHomeomorph G
  have hmem : 0 ∈ H.source := hs.mem_toPartialHomeomorph_source
  have hinv : AnalyticAt ℂ (⇑H.symm) (G 0) := H.analyticAt_symm' (i := L) hmem hG rfl
  refine ⟨H,h0,?_⟩
  filter_upwards [H.open_source.eventually_mem hmem,hG.eventually_analyticAt,
    hG.continuousAt.eventually hinv.eventually_analyticAt,hfG] with z hz h₁ h₂ h₃
  exact ⟨hz,h₁,h₂,h₃⟩

private theorem shrink_bidisk {p : PlanePair → Prop} (hp : ∀ᶠ z in 𝓝 (0 : PlanePair), p z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ Bidisk, p (c • z) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨r,Complex.ofReal_ne_zero.mpr hr.ne',fun z hz => he ?_⟩
  have hn : ‖z‖ < 1 := by
    rw [Prod.norm_def,max_lt_iff]
    simpa only [Bidisk,mem_prod,Metric.mem_ball,dist_zero_right] using hz
  rw [dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr hn

private theorem scaled_direction {H : PartialHomeomorph PlanePair PlanePair}
    {c : ℂ} {z : PlanePair} (hz : z ∈ H.source) (hH : AnalyticAt ℂ (⇑H) z)
    (hinv : AnalyticAt ℂ (⇑H.symm) (H z)) (w : PlanePair) :
    fderiv ℂ (fun y => c⁻¹ • H.symm y) (H z) (fderiv ℂ H z w) = c⁻¹ • w := by
  have hd : DifferentiableAt ℂ (fun y => c⁻¹ • H.symm y) (H z) :=
    hinv.differentiableAt.const_smul _
  have he : (fun y => c⁻¹ • H.symm y) ∘ H =ᶠ[𝓝 z] (fun y => c⁻¹ • id y) :=
    (H.eventually_left_inverse hz).mono fun _ hy => congrArg (c⁻¹ • ·) hy
  have hh := (hd.hasFDerivAt.comp z hH.differentiableAt.hasFDerivAt).unique
    (((hasFDerivAt_id z).const_smul c⁻¹).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hh w

theorem affine_straight (hn : f x ≠ 0) (hf : ∀ e, FlowAt f x e) :
    ∃ E : PartialHomeomorph PlanePair PlanePair, x ∈ E.source ∧ E.target = Bidisk ∧
      (∀ y ∈ E.source, AnalyticAt ℂ (⇑E) y ∧ f y ≠ 0 ∧
        (fderiv ℂ E y (f y)).2 = 0 ∧ ∃ w, (fderiv ℂ E y w).2 ≠ 0) ∧
      ∀ z ∈ E.target, AnalyticAt ℂ (⇑E.symm) z := by
  obtain ⟨H,hx,hH⟩ := flow_inverse hn hf
  obtain ⟨c,hc,hsmall⟩ := shrink_bidisk hH
  let T : PlanePair ≃ₜ PlanePair := Homeomorph.smulOfNeZero c hc
  let D := T.toPartialHomeomorph.trans H
  have ho : IsOpen Bidisk := Metric.isOpen_ball.prod Metric.isOpen_ball
  let E := (D.restrOpen Bidisk ho).symm
  have ht : E.target = Bidisk := by
    change D.source ∩ Bidisk = Bidisk
    exact inter_eq_self_of_subset_right fun z hz => ⟨mem_univ _,(hsmall z hz).1⟩
  have h0 : (0 : PlanePair) ∈ E.target := by rw [ht]; simp [Bidisk]
  have hx' : E.symm 0 = x := by
    change H (c • (0 : PlanePair)) = x
    rw [smul_zero,hx]
  refine ⟨E,hx' ▸ E.map_target h0,ht,?_,?_⟩
  · intro y hy
    let z := c • E y
    obtain ⟨hz,hg,hg',hd⟩ := hsmall (E y) (ht ▸ E.map_source hy)
    have he : H z = y := E.left_inv hy
    have hdir (w : PlanePair) : fderiv ℂ E (H z) (fderiv ℂ H z w) = c⁻¹ • w :=
      scaled_direction hz hg hg' w
    have hy' : AnalyticAt ℂ (⇑E) (H z) := analyticAt_const.smul hg'
    have ht₁ : fderiv ℂ E (H z) (f (H z)) = (c⁻¹,0) := by
      rw [← hd,hdir]
      simp
    have ht₂ : (fderiv ℂ E (H z) (fderiv ℂ H z (0,1))).2 ≠ 0 := by
      rw [hdir]
      simp [hc]
    rw [← he]
    refine ⟨hy',?_,congrArg Prod.snd ht₁,_,ht₂⟩
    intro hzero
    rw [hzero,map_zero] at ht₁
    exact inv_ne_zero hc (congrArg Prod.fst ht₁.symm)
  · intro z hz
    rw [ht] at hz
    exact (hsmall z hz).2.1.comp (f := fun w => c • w) ((c • ContinuousLinearMap.id ℂ PlanePair).analyticAt z)

end Levi.CP2.Bundle
