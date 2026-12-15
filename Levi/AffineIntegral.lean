import Levi.ChartMeasure
import Levi.ConeCofactor

/-!
# Affine change of variables for projective integrals

In each of the three standard affine charts the measure is the pushforward
of ordinary Lebesgue measure with the real density of the chart. Compact
support inside the chart source gives compact support of the pullback.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology MeasureTheory Levi.Reference
open scoped ENNReal

theorem affine_measure (i : Fin 3) :
    fs = Measure.map (chart i).symm
      ((volume : Measure Pair).withDensity (fun z => ENNReal.ofReal (chartDensity z))) := by
  ext s hs
  rw [chartMass i s hs,Measure.map_apply (chart_symm_cont i).measurable hs,
    withDensity_apply _ ((chart_symm_cont i).measurable hs)]

theorem affine_integral (i : Fin 3) {f : P → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂fs) = ∫ z : Pair, chartDensity z * f ((chart i).symm z) ∂volume := by
  rw [affine_measure i,
    integral_map (chart_symm_cont i).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul chartDensity_continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (chartDensity_pos z).le,smul_eq_mul]

theorem affine_compact (i : Fin 3) {f : P → ℝ} (hs : tsupport f ⊆ (chart i).source) :
    HasCompactSupport (f ∘ (chart i).symm) := by
  have hk := (isClosed_tsupport f).isCompact.image_of_continuousOn ((chart i).continuousOn.mono hs)
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro z hz
  exact ⟨(chart i).symm z,subset_tsupport f hz,(chart i).right_inv (mem_univ z)⟩

end Levi.CP2.ConeMetric
