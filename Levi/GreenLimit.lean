import Levi.Transverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the truncation in Green's identity

The energy vanishes almost everywhere on the zero level of the potential.
Consequently convergence of the derivatives of the truncations is needed
only away from zero. Fatou gives integrability of the full energy before
we apply dominated convergence to the two sides of the identity.
-/
namespace Levi.CP2.ConeMetric
open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {u D A : X → ℝ} {g h : ℕ → ℝ → ℝ}

theorem green_limit (hA : AEStronglyMeasurable A μ) (hn : ∀ x, 0 ≤ A x)
    (hz : ∀ᵐ x ∂μ, u x = 0 → A x = 0)
    (hi : Integrable (fun x => D x * u x) μ)
    (hb : ∀ n t, 0 ≤ h n t ∧ h n t ≤ 1)
    (hl : ∀ t, t ≠ 0 → Tendsto (fun n => h n t) atTop (𝓝 1))
    (gb : ∀ n t, |g n t| ≤ |t|)
    (gl : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    (h1 : ∀ n, Integrable (fun x => D x * g n (u x)) μ)
    (h2 : ∀ n, Integrable (fun x => h n (u x) * A x) μ)
    (he : ∀ n, (∫ x, h n (u x) * A x ∂μ) = -(∫ x, D x * g n (u x) ∂μ)) :
    Integrable A μ ∧ (∫ x, A x ∂μ) = -(∫ x, D x * u x ∂μ) := by
  have hg (n : ℕ) (x : X) : |D x * g n (u x)| ≤ |D x * u x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (gb n _) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => h n (u x) * A x) atTop (𝓝 (A x)) := by
    filter_upwards [hz] with x hx
    by_cases h0 : u x = 0
    · simp [hx h0]
    simpa only [one_mul] using (hl _ h0).mul_const (A x)
  have hbound (n : ℕ) : (∫ x, h n (u x) * A x ∂μ) ≤ ∫ x, |D x * u x| ∂μ := by
    rw [he, ← integral_neg]
    exact integral_mono (h1 n).neg hi.abs (fun x => (neg_le_abs _).trans (hg n x))
  have hAi : Integrable A μ := by
    refine ⟨hA, ?_⟩
    exact (Transverse.finite_energy_of_limit h2
      (fun n x => mul_nonneg (hb n (u x)).1 (hn x)) hbound hlim).hasFiniteIntegral
  have ha : Tendsto (fun n => ∫ x, h n (u x) * A x ∂μ) atTop (𝓝 (∫ x, A x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence A
      (fun n => (h2 n).aestronglyMeasurable) hAi ?_ hlim
    intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb n (u x)).1 (hn x))]
    exact mul_le_of_le_one_left (hn x) (hb _ _).2
  have hd : Tendsto (fun n => ∫ x, D x * g n (u x) ∂μ) atTop
      (𝓝 (∫ x, D x * u x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |D x * u x|)
      (fun n => (h1 n).aestronglyMeasurable) hi.abs ?_ ?_
    · exact fun n => Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hg n x
    · exact Eventually.of_forall fun x => (gl (u x)).const_mul (D x)
  exact ⟨hAi, tendsto_nhds_unique (ha.congr he) hd.neg⟩

end Levi.CP2.ConeMetric
