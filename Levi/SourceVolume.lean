import Levi.BoxVolume

/-!
# Positive volume density on a subbox meeting a given plaque

The cone differential rules out kernel vectors with a nonzero transverse
coordinate. If the leaf derivative vanished along a whole disk, the
inverse box would be constant there, which contradicts injectivity.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Metric Levi.FlowBox Levi.Reference Levi.Transverse
open scoped ENNReal

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {x : P} {i : I} {K : Set P}
  {j : Fin 3} {z : PlanePair}

private theorem box_overlap (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source) :
    ∀ᶠ w in 𝓝 z, w ∈ (B.e i).target ∧ (B.e i).symm w ∈ (chart j).source :=
  ((B.e i).open_target.eventually_mem hz).and
    (((B.e i).continuousAt_symm hz).eventually ((chart j).open_source.eventually_mem hj))

theorem Presents.box_ker_snd (h : Presents F B) (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source) (v : PlanePair)
    (hv : fderiv ℂ (chart j ∘ (B.e i).symm) z v = 0) : v.2 = 0 := by
  let e := B.e i
  let f := chart j ∘ e.symm
  let l : ℂ → PlanePair := fun t => z + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z)
  have hl0 : l 0 = z := by simp [l]
  have hf : HasFDerivAt f (fderiv ℂ f z) (l 0) := by
    rw [hl0]
    exact (h.box_analytic hz hj).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (f ∘ l) 0 0 := by
    rw [← hv]
    exact hf.comp_hasDerivAt _ hl
  let γ := rep j ∘ (f ∘ l)
  have hg : HasDerivAt γ 0 0 := by
    have hg' := (rep_analytic j ((f ∘ l) 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd
    rwa [map_zero] at hg'
  have hp (w : PlanePair) (hw : e.symm w ∈ (chart j).source) :
      point (rep j (f w)) = e.symm w := by
    rw [point_eq (rep_ne _ _)]
    exact (chart j).left_inv hw
  have h0 : point (γ 0) ∈ e.source := by
    change point (rep j (f (l 0))) ∈ e.source
    rw [hl0,hp _ hj]
    exact e.map_target hz
  obtain ⟨a,_,ha⟩ := h.differential i (γ 0) (rep_ne _ _) h0
  have ht := ha γ 0 0 rfl hg
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at ht
  have ht' : HasDerivAt (fun t : ℂ => z.2 + t * v.2) 0 0 := by
    apply ht.congr_of_eventuallyEq
    have hn := hl.continuousAt
    rw [ContinuousAt,hl0] at hn
    filter_upwards [hn.eventually (box_overlap hz hj)] with t hw
    change (l t).2 = (e (point (rep j (f (l t))))).2
    rw [hp _ hw.2,e.right_inv hw.1]
  have hu := ((hasDerivAt_id' (0 : ℂ)).mul_const v.2).const_add z.2
  simpa using hu.unique ht'

theorem Presents.boxJac_pos_of_leaf (h : Presents F B) (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source)
    (hn : fderiv ℂ (chart j ∘ (B.e i).symm) z (1,0) ≠ 0) :
    0 < boxJac (B.e i) j z := by
  let f := chart j ∘ (B.e i).symm
  have hk (v : PlanePair) (hv : fderiv ℂ f z v = 0) : v = 0 := by
    have hv' := h.box_ker_snd hz hj v hv
    have he : v = v.1 • ((1,0) : PlanePair) := by ext <;> simp [hv']
    rw [he,map_smul] at hv
    have hv1 := (smul_eq_zero.mp hv).resolve_right hn
    rw [he,hv1,zero_smul]
  refine mul_pos (abs_pos.mpr ?_) (chartDensity_pos _)
  rw [((h.box_analytic hz hj).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  let g := ((fderiv ℂ f z).restrictScalars ℝ).toLinearMap
  have hker : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  exact (LinearMap.isUnit_det g ((LinearMap.isUnit_iff_ker_eq_bot g).mpr hker)).ne_zero

theorem Presents.boxJac_frequently_pos (h : Presents F B) (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source) :
    ∃ᶠ w in 𝓝 z.1, 0 < boxJac (B.e i) j (w,z.2) := by
  let f := chart j ∘ (B.e i).symm
  let g : ℂ → PlanePair := fun w => f (w,z.2)
  have hh : Tendsto (fun w => (w,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).continuousAt
  by_contra hn
  have hd : ∀ᶠ w in 𝓝 z.1, HasDerivAt g 0 w := by
    filter_upwards [not_frequently.mp hn,hh.eventually (box_overlap hz hj)] with w hw hu
    have hn' : fderiv ℂ f (w,z.2) (1,0) = 0 := by
      by_contra hn''
      exact hw (h.boxJac_pos_of_leaf hu.1 hu.2 hn'')
    rw [← hn']
    exact (h.box_analytic hu.1 hu.2).differentiableAt.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2))
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp hd
  have hc : ∀ᶠ w in 𝓝 z.1, g w = g z.1 := by
    filter_upwards [ball_mem_nhds z.1 hr] with w hw
    refine (convex_ball z.1 r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun y hy => (hd hy).differentiableAt.differentiableWithinAt) ?_ hw (mem_ball_self hr)
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy,(hd hy).hasFDerivAt.fderiv]
    ext <;> simp
  have hu := (hc.and (hh.eventually (box_overlap hz hj))).filter_mono
    (nhdsWithin_le_nhds (s := {z.1}ᶜ))
  obtain ⟨w,⟨hw,h1,h2⟩,hne⟩ := (hu.and self_mem_nhdsWithin).exists
  exact hne (congrArg Prod.fst ((B.e i).symm.injOn h1 hz ((chart j).injOn h2 hj hw)))

theorem Presents.box_volume_lower (h : Presents F B) {s : Set PlanePair}
    (hs : MeasurableSet s) (ht : s ⊆ (B.e i).target)
    (ha : MapsTo (B.e i).symm s (chart j).source) (hk : MapsTo (B.e i).symm s Kᶜ)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ w ∈ s, c ≤ boxJac (B.e i) j w) :
    Measure.map (B.e i).symm (volume.restrict s) ≤ ENNReal.ofReal c⁻¹ • fs.restrict Kᶜ := by
  let e := B.e i
  have hu := e.continuousOn_symm.mono ht
  refine Measure.le_iff.mpr ?_
  intro T hT
  let D := e.symm ⁻¹' T ∩ s
  have hd : MeasurableSet D := by
    unfold D
    rw [inter_comm,← Subtype.image_preimage_coe]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (hu.restrict.measurable hT)
  have ht' : D ⊆ e.target := fun w hw => ht hw.2
  have ha' : MapsTo e.symm D (chart j).source := fun w hw => ha hw.2
  rw [Measure.map_apply_of_aemeasurable (hu.aemeasurable hs) hT,Measure.restrict_apply' hs,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hT,ENNReal.ofReal_inv_of_pos hc]
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume D) :=
      (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      apply mul_le_mul_left'
      calc
        _ = ∫⁻ _ in D, ENNReal.ofReal c := (setLIntegral_const D _).symm
        _ ≤ ∫⁻ w in D, ENNReal.ofReal (boxJac e j w) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hd] with w hw
          exact ENNReal.ofReal_le_ofReal (hbd w hw.2)
        _ = fs (e.symm '' D) := (h.box_mass hd ht' ha').symm
        _ ≤ _ := by
          apply measure_mono
          rintro _ ⟨w,hw,rfl⟩
          exact ⟨hw.1,hk hw.2⟩

local notation "𝔻" => ball (0 : ℂ) 1

/-- A comparison with the transverse density near one point of the plaque
suffices. The leaf disk in the resulting source box need not be centered
at the original point. -/
theorem Presents.sourceBox_of_local (h : Presents F B) (hK : B.atlas.Witness K)
    (hi : x ∈ (B.e i).source) {Q : P → ℝ}
    (hc : ∃ c > 0, ∀ᶠ y in 𝓝 x, y ∈ Kᶜ →
      c * diskDensity (𝔻 \ B.atlas.trace K i) (B.t i y)^2 ≤ Q y) :
    Nonempty (SourceBox B K Q i (B.t i x)) := by
  obtain ⟨c,hc,hQ⟩ := hc
  let e := B.e i
  let z := e x
  let p := z.2
  let D := B.atlas.trace K i
  obtain ⟨j,hj⟩ := chart_cover x
  have hz : z ∈ e.target := e.map_source hi
  have he : e.symm z = x := e.left_inv hi
  have hj' : e.symm z ∈ (chart j).source := by rwa [he]
  have hf := h.boxJac_frequently_pos hz hj'
  let Good : PlanePair → Prop := fun w =>
    w ∈ e.target ∧ e.symm w ∈ (chart j).source ∧
      (e.symm w ∈ Kᶜ → c * diskDensity (𝔻 \ D) w.2 ^ 2 ≤ Q (e.symm w))
  have hg : ∀ᶠ w in 𝓝 z, Good w := by
    have ht := e.continuousAt_symm hz
    rw [ContinuousAt,he] at ht
    filter_upwards [box_overlap hz hj',ht.eventually hQ] with w hw hq
    refine ⟨hw.1,hw.2,fun hn => ?_⟩
    have hm : B.t i (e.symm w) = w.2 := congrArg Prod.snd (e.right_inv hw.1)
    rw [← hm]
    exact hq hn
  have hh : Tendsto (fun w => (w,p)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨a,hp,hg'⟩ := (hf.and_eventually (hh.eventually hg.eventually_nhds)).exists
  let b := (a,p)
  have hb : Good b := hg'.self_of_nhds
  let k := boxJac e j b / 2
  have hk : 0 < k := half_pos hp
  have hbd : ∀ᶠ w in 𝓝 b, Good w ∧ k < boxJac e j w :=
    hg'.and ((h.boxJac_cont hb.1 hb.2.1).eventually (lt_mem_nhds (half_lt_self hp)))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hbd
  let A := ball a r
  let V := ball p r
  have hu (w) (hw : w ∈ A ×ˢ V) : Good w ∧ k < boxJac e j w := by
    apply hr'
    rw [Prod.dist_eq]
    exact max_lt hw.1 hw.2
  have hd (w) (hw : w ∈ A ×ˢ V) : w ∈ 𝔻 ×ˢ 𝔻 := by
    rw [← B.target i]
    exact (hu w hw).1.1
  have hV : V ⊆ 𝔻 := fun t ht => (hd (a,t) ⟨mem_ball_self hr,ht⟩).2
  have hA : A ⊆ 𝔻 := fun t ht => (hd (t,p) ⟨ht,mem_ball_self hr⟩).1
  let S := A ×ˢ (V \ D)
  have hS : MeasurableSet S := by
    have heq : V \ D = V ∩ (𝔻 \ D) := by
      ext y
      exact ⟨fun hy => ⟨hy.1,hV hy.1,hy.2⟩,fun hy => ⟨hy.1,hy.2.2⟩⟩
    unfold S
    rw [heq]
    exact isOpen_ball.measurableSet.prod
      (isOpen_ball.inter (transverse_open_of_witness hK i)).measurableSet
  have hs (w) (hw : w ∈ S) := hu w ⟨hw.1,hw.2.1⟩
  have hsK : MapsTo e.symm S Kᶜ := by
    intro w hw hn
    have ht := (hs w hw).1.1
    exact hw.2.2 ⟨e.symm w,⟨e.map_target ht,hn⟩,congrArg Prod.snd (e.right_inv ht)⟩
  refine ⟨⟨V,A,ball_mem_nhds _ hr,hV,isOpen_ball.measurableSet,hA,
    isOpen_ball.measurableSet,isOpen_ball.measure_pos _ ⟨a,mem_ball_self hr⟩,c,k⁻¹,hc,?_,?_⟩⟩
  · exact h.box_volume_lower hS (fun w hw => (hs w hw).1.1)
      (j := j) (fun w hw => (hs w hw).1.2.1) hsK hk (fun w hw => (hs w hw).2.le)
  · exact fun w hw => (hs w hw).1.2.2 (hsK hw)

end Levi.CP2
