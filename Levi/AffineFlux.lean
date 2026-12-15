import Levi.CofactorFlux

/-!
# Vanishing of the total coordinate divergence

Each component of the flux is supported in the support of the potential.
Its directional derivative integrates to zero on the full affine chart.
-/
namespace Levi.CP2.ConeMetric
open MeasureTheory Levi.Transverse.Plaque
open scoped ContDiff

theorem divFlux_integral_zero {G : Pair → Bilinear (Cot Pair)} {f : Pair → ℝ}
    (hG : ContDiff ℝ 1 G) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ z, divFlux pairBasis G f z ∂volume) = 0 := by
  letI : (volume : Measure Pair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let a (i : Fin 2 ⊕ Fin 2) (z : Pair) :=
    G z (fderiv ℝ f z) (pairBasis.coord i).toContinuousLinearMap
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have ha (i) : ContDiff ℝ 1 (a i) :=
    (hG.clm_apply hd).clm_apply contDiff_const
  have hs (i) : HasCompactSupport (a i) := by
    apply hc.mono'
    intro x hx
    by_contra hh
    apply hx
    simp [a, fderiv_of_not_mem_tsupport ℝ hh]
  let d (i : Fin 2 ⊕ Fin 2) (z : Pair) := fderiv ℝ (a i) z (pairBasis i)
  have hi (i) : Integrable (d i) volume ∧ (∫ z, d i z ∂volume) = 0 :=
    integral_lip_direction volume (ha i).locallyLipschitz (hs i) (pairBasis i)
  change (∫ z, ∑ i, d i z ∂volume) = 0
  rw [integral_finset_sum Finset.univ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

end Levi.CP2.ConeMetric
