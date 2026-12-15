import Levi.Truncate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth test profiles for Green's formula

Use a smooth cutoff on the squared real variable as the second derivative.
Two primitives based at zero vanish on the same interval around zero. The
second derivative is bounded by one, so the first derivatives converge by
dominated convergence, also on negatively oriented intervals.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology MeasureTheory
open scoped ContDiff Interval

private def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

private theorem prim_deriv {f : ℝ → ℝ} (hc : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem prim_smooth {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (prim f) := by
  have hd := prim_deriv hs.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩
  rwa [show deriv (prim f) = f from funext fun t => (hd t).deriv]

private theorem prim_zero {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), f t = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), prim f t = 0 := by
  obtain ⟨a,b,h0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
  have he : EqOn f (fun _ => (0:ℝ)) [[0,t]] :=
    fun _ hx => hsub (ordConnected_Ioo.uIcc_subset h0 ht hx)
  exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero

private def cutoff (n : ℕ) (t : ℝ) := Real.smoothTransition ((n:ℝ) * t^2 - 1)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

private theorem cutoff_zero (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), cutoff n t = 0 := by
  have hc : Continuous (fun t : ℝ => (n:ℝ) * t^2) :=
    continuous_const.mul (continuous_id.pow 2)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simp : (n:ℝ) * 0^2 < 1))]
    with t ht
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt ht))

private theorem cutoff_bound (n : ℕ) (t : ℝ) : ‖cutoff n t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cutoff n t from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem cutoff_limit (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n => cutoff n t) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ) * t^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [hl.eventually (eventually_ge_atTop 2)] with n hn
  exact (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (n:ℝ) * t^2 - 1)).symm

private theorem prim_limit (t : ℝ) :
    Tendsto (fun n => prim (cutoff n) t) atTop (𝓝 t) := by
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  have hl := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := t) (F := cutoff) (f := fun _ => (1:ℝ)) (l := atTop)
    (fun _ => (1:ℝ))
    (Eventually.of_forall fun n => (cutoff_smooth n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x _ => cutoff_bound n x)
    (continuous_const.intervalIntegrable _ _) (hz.mono fun x hx _ => cutoff_limit x hx)
  simpa [prim,intervalIntegral.integral_const] using hl

theorem green_profiles :
    ∃ (F g h : ℕ → ℝ → ℝ), (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), F n t = 0) ∧
      (∀ n t, HasDerivAt (F n) (g n t) t) ∧ (∀ n t, HasDerivAt (g n) (h n t) t) ∧
      (∀ n t, 0 ≤ h n t ∧ h n t ≤ 1) ∧
      (∀ t, t ≠ 0 → Tendsto (fun n => h n t) atTop (𝓝 1)) ∧
      (∀ n t, |g n t| ≤ |t|) ∧ (∀ t, Tendsto (fun n => g n t) atTop (𝓝 t)) := by
  refine ⟨fun n => prim (prim (cutoff n)), fun n => prim (cutoff n), cutoff,
    fun n => prim_smooth (prim_smooth (cutoff_smooth n)),
    fun n => prim_zero (prim_zero (cutoff_zero n)),
    fun n => prim_deriv (prim_smooth (cutoff_smooth n)).continuous,
    fun n => prim_deriv (cutoff_smooth n).continuous,
    fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    cutoff_limit,?_,prim_limit⟩
  intro n t
  simpa [prim,Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := cutoff n) (C := 1) (fun x _ => cutoff_bound n x)

end Levi.CP2.ConeMetric
