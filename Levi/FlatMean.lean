import Levi.FlatCalculus
import Levi.FlatParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivative of a localized Euclidean mean

The derivative under the integral is controlled on a compact cylinder
around the scale in question. Integration by parts in the six real
directions then replaces the derivative of the averaged gradient by
a weighted integral of the Laplacian. No division by the scale occurs.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {g φ χ : Vec → ℝ}

private theorem integrable_slice (hg : Continuous g) (hc : Continuous χ)
    (ht : HasCompactSupport χ) (x : Vec) (t : ℝ) :
    Integrable (fun y => g (x + t • y) * χ y) volume :=
  ((hg.comp (continuous_const.add (continuous_const.smul continuous_id))).mul
    hc).integrable_of_hasCompactSupport (ht.mul_left (f := fun y => g (x + t • y)))

private theorem mean_deriv (hg : ContDiff ℝ ∞ g) (hc : Continuous χ)
    (ht : HasCompactSupport χ) (x : Vec) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, g (x + s • y) * χ y ∂volume)
      (∫ y, along y g (x + t • y) * χ y ∂volume) t := by
  let D (p : ℝ × Vec) := along p.2 g (x + p.1 • p.2)
  have hD : Continuous D :=
    ((hg.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd
  have hK : IsCompact (tsupport χ) := ht
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn
    hD.continuousOn
  have hb : Integrable (fun y => C * ‖χ y‖) volume :=
    (hc.integrable_of_hasCompactSupport ht).norm.const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => g (x + s • y) * χ y)
    (F' := fun s y => D (s,y) * χ y) zero_lt_one
    (Eventually.of_forall (fun s => (integrable_slice hg.continuous hc ht x s).aestronglyMeasurable))
    (integrable_slice hg.continuous hc ht x t)
    (((hD.comp (continuous_const.prodMk continuous_id)).mul hc).aestronglyMeasurable)
    ?_ hb ?_).2
  · refine Eventually.of_forall fun y s hs => ?_
    rw [norm_mul]
    by_cases hy : y ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_right (hC (s,y) ⟨ball_subset_closedBall hs,hy⟩) (norm_nonneg _)
    · have hz : χ y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ Function.support χ from hn))
      simp [hz]
  · refine Eventually.of_forall fun y s _ => ?_
    have ha : HasDerivAt (fun r : ℝ => x + r • y) y s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const y).const_add x
    exact (((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ha).mul_const (χ y))

private theorem moment_parts (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hd : ∀ i y, along (unitA i) φ y = -(coordA i y * χ y))
    (x : Vec) (t : ℝ) (i : Ax) :
    t * (∫ y, along (unitA i) g (x + t • y) * φ y ∂volume) =
      ∫ y, g (x + t • y) * (coordA i y * χ y) ∂volume := by
  rw [scaled_parts hg hp hs x t (unitA i)]
  simp only [hd,mul_neg,integral_neg,neg_neg]

private theorem mean_diff (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport φ) (ht : HasCompactSupport χ)
    (hd : ∀ i y, along (unitA i) φ y = -(coordA i y * χ y)) (x : Vec) (t : ℝ) :
    (∫ y, along y g (x + t • y) * χ y ∂volume) =
      t * (∫ y, (∑ i : Ax, along (unitA i) (along (unitA i) g) (x + t • y)) *
        φ y ∂volume) := by
  let A (i : Ax) (y : Vec) := along (unitA i) g (x + t • y) * (coordA i y * χ y)
  let B (i : Ax) (y : Vec) := along (unitA i) (along (unitA i) g) (x + t • y) * φ y
  have ha (i : Ax) : Integrable (A i) volume :=
    integrable_slice (contDiff_along hg (unitA i)).continuous
      ((coordA i).continuous.mul hc.continuous) (ht.mul_left (f := coordA i)) x t
  have hb (i : Ax) : Integrable (B i) volume :=
    integrable_slice (contDiff_along (contDiff_along hg (unitA i)) (unitA i)).continuous
      hp.continuous hs x t
  have he (y : Vec) : along y g (x + t • y) * χ y = ∑ i : Ax, A i y := by
    have hv := congrArg (fderiv ℝ g (x + t • y)) (sum_axes y).symm
    rw [along,hv,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    unfold A along
    ring
  have he' (y : Vec) : (∑ i : Ax, along (unitA i) (along (unitA i) g) (x + t • y)) *
      φ y = ∑ i : Ax, B i y := Finset.sum_mul _ _ _
  simp_rw [he,he']
  rw [integral_finset_sum Finset.univ (fun i _ => ha i),
    integral_finset_sum Finset.univ (fun i _ => hb i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (moment_parts (contDiff_along hg (unitA i)) hp hs hd x t i).symm

/-- The slope of the localized mean of a first derivative equals the
corresponding first moment of the Laplacian, also at scale zero. -/
theorem mean_slope {f φ χ : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport φ) (ht : HasCompactSupport χ)
    (hd : ∀ i y, along (unitA i) φ y = -(coordA i y * χ y)) (x : Vec) (i : Ax) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, along (unitA i) f (x + s • y) * χ y ∂volume)
      (∫ y, flatLap f (x + t • y) * (coordA i y * χ y) ∂volume) t := by
  have hg := contDiff_along hf (unitA i)
  apply (mean_deriv hg hc.continuous ht x t).congr_deriv
  rw [mean_diff hg hp hc hs ht hd]
  have he (z : Vec) :
      (∑ j : Ax, along (unitA j) (along (unitA j) (along (unitA i) f)) z) =
        along (unitA i) (flatLap f) z :=
    (flatLap_eq hg.contDiffAt).symm.trans (flatLap_along hf (unitA i) z)
  simp_rw [he]
  exact moment_parts (contDiff_flatLap hf) hp hs hd x t i

end Levi.CP2.ConeMetric
