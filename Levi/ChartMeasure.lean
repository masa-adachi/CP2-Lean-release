import Levi.RotateJac
import Levi.Source
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Projective volume in a standard affine coordinate patch

The reference measure is initially defined in a four-real-coordinate
model. The identification with the two complex affine coordinates
preserves Lebesgue measure exactly.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Metric Levi.FlowBox Levi.LocalStokes Levi.Reference
open scoped NNReal ENNReal

abbrev PlanePair := ℂ × ℂ

def packCoord (x : E) : PlanePair := (⟨x 0,x 1⟩,⟨x 2,x 3⟩)

theorem pack_preserving : MeasurePreserving packCoord volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (n := 3) (fun _ => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0
  have h3 := volume_preserving_finTwoArrow ℝ
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod (((MeasurePreserving.id (volume : Measure ℝ)).prod h3).comp h2)
  have h5 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)).symm _
  have h6 := Complex.volume_preserving_equiv_real_prod.symm _
  exact (h6.prod h6).comp (h5.comp (h4.comp h1))

def chartDensity (z : PlanePair) : ℝ := ((1 + ‖z.1‖^2 + ‖z.2‖^2)^3)⁻¹

theorem chartDensity_pos (z : PlanePair) : 0 < chartDensity z := by
  unfold chartDensity
  positivity

theorem chartDensity_continuous : Continuous chartDensity := by
  unfold chartDensity
  exact (((continuous_const.add (continuous_fst.norm.pow 2)).add
    (continuous_snd.norm.pow 2)).pow 3).inv₀ (fun x => by positivity)

theorem chartDensity_pack (x : E) : chartDensity (packCoord x) = rho x := by
  simp [packCoord,chartDensity,rho,denominator,Fin.sum_univ_four,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem chart_pack (x : E) : (chart 0).symm (packCoord x) = affine x := by

  have he : rep 0 (packCoord x) = Reference.lift x := by
    funext i
    fin_cases i <;> rfl
  exact Subtype.ext (congrArg proj he)

theorem chart_symm_cont (i : Fin 3) : Continuous ((chart i).symm : PlanePair → P) :=
  continuous_iff_continuousOn_univ.mpr (chart i).continuousOn_symm

def ChartMass (i : Fin 3) : Prop :=
  ∀ s : Set P, MeasurableSet s →
    fs s = ∫⁻ z in (chart i).symm ⁻¹' s, ENNReal.ofReal (chartDensity z)

theorem chartMass_zero : ChartMass 0 := by
  intro s hs
  have hmap := affine_continuous.measurable
  rw [fs,Measure.map_apply hmap hs,affineMeasure,withDensity_apply _ (hmap hs)]
  have he := pack_preserving.setLIntegral_comp_preimage
    ((chart_symm_cont 0).measurable hs) chartDensity_continuous.measurable.ennreal_ofReal
  rw [← he]
  rw [Set.preimage_preimage,show (fun x => (chart 0).symm (packCoord x)) = affine from funext chart_pack]
  simp_rw [chartDensity_pack]


private theorem rotateDensity (z : PlanePair) (hz : z.1 ≠ 0) :
    (‖z.1‖ ^ 6)⁻¹ * chartDensity (rotateCoord z) = chartDensity z := by
  have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he : 1 + ‖z.2 / z.1‖^2 + ‖(1 : ℂ) / z.1‖^2 =
      (1 + ‖z.1‖^2 + ‖z.2‖^2) / ‖z.1‖^2 := by
    rw [norm_div,norm_div,norm_one]
    field_simp
    ring
  simp only [chartDensity,rotateCoord,he,div_pow,← pow_mul]
  rw [← mul_inv, mul_div_cancel₀ _ (pow_ne_zero _ hn)]

private theorem rotatePoint (j : Fin 3) (z : PlanePair) (hz : z.1 ≠ 0) :
    (chart (j+1)).symm (rotateCoord z) = (chart j).symm z := by
  have h : (chart j).symm z ∈ (chart (j+1)).source :=
    (chart_mem_iff (rep_ne j z)).mpr (by rw [rep_first]; exact hz)
  have he : chart (j+1) ((chart j).symm z) = rotateCoord z := by
    rw [show (chart j).symm z = mk (rep j z) (rep_ne j z) from rfl,chart_mk,
      show j+1+1 = j+2 by ring,show j+1+2 = j from (show ∀ a : Fin 3, a+1+2 = a by decide) j,
      rep_self,rep_first,rep_second]
    rfl
  rw [← he,(chart (j+1)).left_inv h]

private theorem fst_ne_ae : ∀ᵐ z : PlanePair ∂volume, z.1 ≠ 0 := by
  rw [ae_iff,show {z : PlanePair | ¬ z.1 ≠ 0} = {(0 : ℂ)} ×ˢ (univ : Set ℂ) by
    ext z; simp,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]

private theorem snd_ne_ae : ∀ᵐ z : PlanePair ∂volume, z.2 ≠ 0 := by
  rw [ae_iff,show {z : PlanePair | ¬ z.2 ≠ 0} = (univ : Set ℂ) ×ˢ {(0 : ℂ)} by
    ext z; simp,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

theorem ChartMass.next {i : Fin 3} (h : ChartMass i) :
    ChartMass (i+1) := by
  intro s hs
  let U := ((chart i).symm ⁻¹' s) ∩ {z : PlanePair | z.1 ≠ 0}
  have hu : MeasurableSet U :=
    ((chart_symm_cont i).measurable hs).inter (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have ha : U =ᵐ[volume] (chart i).symm ⁻¹' s := by
    filter_upwards [fst_ne_ae] with z hz
    exact propext ⟨And.left,fun h => ⟨h,hz⟩⟩
  have hb : rotateCoord '' U =ᵐ[volume] (chart (i+1)).symm ⁻¹' s := by
    filter_upwards [snd_ne_ae] with z hz
    apply propext
    constructor
    · rintro ⟨w,hw,rfl⟩
      change (chart (i+1)).symm (rotateCoord w) ∈ s
      rw [rotatePoint i w hw.2]
      exact hw.1
    · intro h
      let w := (z.2⁻¹,z.1 / z.2)
      have hn : w.1 ≠ 0 := inv_ne_zero hz
      have hw : rotateCoord w = z := by
        simp only [rotateCoord,w,div_inv_eq_mul,div_mul_cancel₀ _ hz,one_mul,Prod.mk.eta]
      refine ⟨w,⟨?_,hn⟩,hw⟩
      rw [mem_preimage,← rotatePoint i w hn,hw]
      exact h
  have hi : InjOn rotateCoord U := by
    intro z h w k e
    apply (chart i).symm.injOn (mem_univ z) (mem_univ w)
    rw [← rotatePoint i z h.2,← rotatePoint i w k.2,e]
  have hf (z) (hz : z ∈ U) : HasFDerivWithinAt rotateCoord (fderiv ℝ rotateCoord z) U z := by
    exact ((rotate_diff z hz.2).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  letI : (volume : Measure PlanePair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [h s hs,← Measure.restrict_congr_set ha,← Measure.restrict_congr_set hb,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hu hf hi]
  apply setLIntegral_congr_fun hu
  filter_upwards with z hz
  rw [rotate_det z hz.2,
    ← ENNReal.ofReal_mul (by positivity),rotateDensity z hz.2]

theorem chartMass (i : Fin 3) : ChartMass i := by
  fin_cases i
  · exact chartMass_zero
  · exact chartMass_zero.next
  · exact chartMass_zero.next.next

end Levi.CP2
