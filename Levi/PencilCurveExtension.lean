import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic extension of a real analytic complex-valued curve

Use the same scalar coefficients over the complex numbers. In one
variable the operator norm of each coefficient map is unchanged, so the
complex series converges throughout the original radius.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology FormalMultilinearSeries

theorem real_curve_extension {f : ℝ → ℂ} (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, F t = f t := by
  obtain ⟨p,r,hp⟩ := hf
  let q := ofScalars ℂ p.coeff
  have hr : p.radius ≤ q.radius := by
    apply radius_le_of_le
    intro n
    unfold q
    rw [ofScalars_norm,norm_apply_eq_norm_coef]
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans hr))
  refine ⟨q.sum,hq.analyticAt,?_⟩
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp.hasFPowerSeriesAt,
    ht.eventually (hasFPowerSeriesAt_iff'.mp hq.hasFPowerSeriesAt)] with t h₁ h₂
  simp only [sub_zero,Complex.real_smul,Complex.ofReal_pow] at h₁
  simp only [q,sub_zero,coeff_ofScalars,smul_eq_mul] at h₂
  exact h₂.unique h₁

end Levi.ConePencil
