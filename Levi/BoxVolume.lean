import Levi.ChartMeasure

/-!
# Volume comparison for the coordinates of a regular flow box

Compute the pullback of the reference measure using the holomorphic inverse
box. This gives the upper bound directly. For the lower bound we can move
the leaf coordinate along the central plaque while fixing the transversal.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Metric Levi.FlowBox Levi.Reference Levi.Transverse
open scoped ENNReal

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {x : P} {i : I} {K : Set P}
  {j : Fin 3} {z : PlanePair}

private theorem measurable_local_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {f : X → Y} {U : Set X} {s : Set Y} (hf : ContinuousOn f U)
    (hu : MeasurableSet U) (hs : MeasurableSet s) : MeasurableSet (U ∩ f ⁻¹' s) := by
  rw [← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtype_coe hu).measurableSet_image' (hf.restrict.measurable hs)

def boxJac (e : PartialHomeomorph P PlanePair) (j : Fin 3) (z : PlanePair) : ℝ :=
  |(fderiv ℝ (chart j ∘ e.symm) z).det| * chartDensity (chart j (e.symm z))

theorem Presents.box_analytic (h : Presents F B) (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source) :
    AnalyticAt ℂ (chart j ∘ (B.e i).symm) z := by
  have ha := h.hol.affine i ((B.e i).map_target hz) j hj
  rwa [(B.e i).right_inv hz] at ha

theorem Presents.boxJac_cont (h : Presents F B) (hz : z ∈ (B.e i).target)
    (hj : (B.e i).symm z ∈ (chart j).source) :
    ContinuousAt (boxJac (B.e i) j) z := by
  have ha := h.box_analytic hz hj
  have hd : ContDiffAt ℝ 1 (chart j ∘ (B.e i).symm) z := ha.contDiffAt.restrict_scalars ℝ
  have hd' := (hd.fderiv_right (m := 0) (by simp)).continuousAt
  exact ((ContinuousLinearMap.continuous_det.continuousAt.comp hd').abs).mul
    (chartDensity_continuous.continuousAt.comp ha.continuousAt)

theorem Presents.box_mass (h : Presents F B) {s : Set PlanePair} (hs : MeasurableSet s)
    (ht : s ⊆ (B.e i).target) (ha : MapsTo (B.e i).symm s (chart j).source) :
    fs ((B.e i).symm '' s) = ∫⁻ z in s, ENNReal.ofReal (boxJac (B.e i) j z) := by
  let e := B.e i
  let f := chart j ∘ e.symm
  have hm : MeasurableSet (e.symm '' s) := by
    rw [e.symm.image_eq_target_inter_inv_preimage ht]
    exact measurable_local_preimage e.continuousOn e.open_source.measurableSet hs
  have he : (chart j).symm ⁻¹' (e.symm '' s) = f '' s := by
    ext w
    constructor
    · rintro ⟨v,hv,hvw⟩
      refine ⟨v,hv,?_⟩
      change chart j (e.symm v) = w
      rw [hvw,(chart j).right_inv (mem_univ w)]
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,hv,((chart j).left_inv (ha hv)).symm⟩
  have hi : InjOn f s := (chart j).injOn.comp (e.symm.injOn.mono ht) ha
  have hf (w) (hw : w ∈ s) : HasFDerivWithinAt f (fderiv ℝ f w) s w :=
    (((h.box_analytic (ht hw) (ha hw)).differentiableAt).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  letI : (volume : Measure PlanePair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [chartMass j _ hm,he,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf hi]
  apply setLIntegral_congr_fun hs
  filter_upwards with w hw
  rw [boxJac,ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

theorem Presents.box_volume_upper (h : Presents F B) (hi : x ∈ (B.e i).source) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ U ⊆ (B.e i).source ∧ ∃ C : ℝ,
      Measure.map (B.e i) (fs.restrict U) ≤ ENNReal.ofReal C • volume := by
  obtain ⟨j,hj⟩ := chart_cover x
  let e := B.e i
  let J := boxJac e j
  let C := J (e x) + 1
  have hJ : ContinuousAt J (e x) :=
    h.boxJac_cont (e.map_source hi) (by rwa [e.left_inv hi])
  have hbd : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ (chart j).source ∧ J (e y) < C := by
    have ht := hJ.comp (e.continuousAt hi)
    exact (e.open_source.eventually_mem hi).and (((chart j).open_source.eventually_mem hj).and
      (ht.eventually (gt_mem_nhds (lt_add_one _))))
  obtain ⟨U,hU,hu,hx⟩ := _root_.mem_nhds_iff.mp hbd
  have hsub : U ⊆ e.source := fun y hy => (hU hy).1
  refine ⟨U,hu.mem_nhds hx,hu,hsub,C,Measure.le_iff.mpr ?_⟩
  intro s hs
  have he : e ⁻¹' s ∩ U = e.symm '' (s ∩ e '' U) := by
    ext y
    constructor
    · rintro ⟨hy,hy'⟩
      exact ⟨e y,⟨hy,y,hy',rfl⟩,e.left_inv (hsub hy')⟩
    · rintro ⟨w,⟨hw,y,hy,rfl⟩,rfl⟩
      rw [e.left_inv (hsub hy)]
      exact ⟨hw,hy⟩
  have hm := hs.inter (e.isOpen_image_of_subset_source hu hsub).measurableSet
  have ht : s ∩ e '' U ⊆ e.target := by
    rintro _ ⟨_,y,hy,rfl⟩
    exact e.map_source (hsub hy)
  have ha : MapsTo e.symm (s ∩ e '' U) (chart j).source := by
    rintro _ ⟨_,y,hy,rfl⟩
    rw [e.left_inv (hsub hy)]
    exact (hU hy).2.1
  rw [Measure.map_apply_of_aemeasurable ((e.continuousOn.mono hsub).aemeasurable hu.measurableSet) hs,
    Measure.restrict_apply' hu.measurableSet,Measure.smul_apply,smul_eq_mul,he,h.box_mass hm ht ha]
  calc
    _ ≤ ∫⁻ _ in s ∩ e '' U, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with w hw
      obtain ⟨y,hy,rfl⟩ := hw.2
      exact ENNReal.ofReal_le_ofReal (hU hy).2.2.le
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_left' (measure_mono inter_subset_left) _

end Levi.CP2
