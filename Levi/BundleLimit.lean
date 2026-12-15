import Levi.BundleXi
import Levi.AffineIntegral

/-!
# Passing from compact supports to the complement

Extend the density by zero on the deleted set. The reference curvature
already vanishes there. The metric cutoffs therefore recover the integral
of their difference by dominated convergence, without any assumption on
the volume of the deleted set.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.Reference ConeMetric
open scoped ENNReal

theorem cut_identity {K : Set P} (hc : IsClosed K) {m : P → ℝ}
    (c : MetricCutoffs K m) {g D : P → ℝ} (hg : Continuous g)
    (hz : ∀ᶠ y in 𝓝ˢ K, g y = 0) (hi : IntegrableOn D Kᶜ fs)
    (he : Tendsto (fun n => ∫ x, c.cut n x * (D x - g x) ∂fs) atTop (𝓝 0)) :
    (∫ x in Kᶜ, D x ∂fs) = ∫ x, g x ∂fs := by
  let f := Kᶜ.indicator D
  have hf : Integrable f fs := (integrable_indicator_iff hc.measurableSet.compl).mpr hi
  have hgi : Integrable g fs := hg.integrable_of_hasCompactSupport (isClosed_tsupport g).isCompact
  have hy : ∀ x ∈ K, g x = 0 := hz.self_of_nhdsSet
  have heq (n : ℕ) (x : P) : c.cut n x * (D x - g x) = c.cut n x * (f x - g x) := by
    by_cases hx : x ∈ Kᶜ
    · rw [show f x = D x from indicator_of_mem hx D]
    have hcut : c.cut n x = 0 := by
      by_contra h
      exact hx (c.support n (subset_tsupport (c.cut n) h))
    rw [hcut,zero_mul,zero_mul]
  simp_rw [heq] at he
  have hfg : Integrable (fun x => f x - g x) fs := hf.sub hgi
  have ht : Tendsto (fun n => ∫ x, c.cut n x * (f x - g x) ∂fs) atTop
      (𝓝 (∫ x, f x - g x ∂fs)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x - g x|)
      (fun n => (c.lip n).continuous.aestronglyMeasurable.mul hfg.aestronglyMeasurable)
      hfg.abs ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (c.range n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (c.range n x).2
    · apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ Kᶜ
      · simpa only [one_mul] using (c.limit x hx).mul_const (f x - g x)
      simp only [show f x = 0 from indicator_of_not_mem hx D,hy x (by simpa using hx),
        sub_zero,mul_zero]
      exact tendsto_const_nhds
  have hzero := tendsto_nhds_unique ht he
  rw [integral_sub hf hgi,sub_eq_zero] at hzero
  rw [← integral_indicator hc.measurableSet.compl]
  exact hzero

theorem cut_contradiction {K : Set P} (hc : IsClosed K) {m : P → ℝ}
    (c : MetricCutoffs K m) {g D : P → ℝ} (hg : Continuous g)
    (hz : ∀ᶠ y in 𝓝ˢ K, g y = 0) (hp : 0 < ∫ x, g x ∂fs)
    (hD : ∀ x ∈ Kᶜ, D x ≤ 0) (hi : IntegrableOn D Kᶜ fs)
    (he : Tendsto (fun n => ∫ x, c.cut n x * (D x - g x) ∂fs) atTop (𝓝 0)) :
    False := by
  apply not_le_of_gt hp
  rw [← cut_identity hc c hg hz hi he,← integral_indicator hc.measurableSet.compl]
  apply integral_nonpos
  intro x
  by_cases hx : x ∈ Kᶜ
  · exact (indicator_of_mem hx D).trans_le (hD x hx)
  exact (indicator_of_not_mem hx D).le

/-- Affine Lebesgue integrability of a cost on the complement, extended by zero. -/
theorem affine_cost (m : Fin 3) {K : Set P} (hc : IsClosed K) {f : P → ℝ}
    (hi : IntegrableOn f Kᶜ fs) :
    Integrable (fun z => chartDensity z * Kᶜ.indicator f ((chart m).symm z)) volume := by
  have hf := (integrable_indicator_iff hc.measurableSet.compl).mpr hi
  rw [ConeMetric.affine_measure m] at hf
  have h := (integrable_withDensity_iff_integrable_smul'
    chartDensity_continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
    (hf.comp_measurable (chart_symm_cont m).measurable)
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (chartDensity_pos _).le,
    smul_eq_mul] using h

end Levi.CP2.Bundle
