import Levi.ApproxBarriers
import Levi.FSMean

/-!
# Controlling the constant residual of a Poisson approximation

The zero averages of the source and the Laplacian bound the constant
residual by the uniform error of the approximating source. A constant
shift of the potential preserves this estimate.
-/

namespace Levi.CP2.ConeMetric
open Filter Set MeasureTheory Levi.Reference Levi.Transverse

theorem lap_sub_const (ψ : P → ℝ) (C : ℝ) (x : P) :
    lap (fun y => ψ y - C) x = lap ψ x := by
  have he (v : Vec) (j : Fin 3) : line (fun y => ψ y - C) v j =
      (fun z => line ψ v j z - C) := rfl
  simp only [lap, lapAt, he, planarLap, fderiv_sub_const]

theorem approx_mean {h f ψ : P → ℝ} {c ε : ℝ}
    (hh : Continuous h) (hm : (∫ x, h x ∂fs) = 0) (he : 0 < ε)
    (hf : ∀ x, |f x - h x| < ε / 3)
    (hs : ∀ x, SmoothScalarAt ψ x) (hl : ∀ x, lap ψ x + f x = c) :
    ∀ (C : ℝ) (x : P), |lap (fun y => ψ y - C) x + h x| < ε := by
  have hv : 0 < fs.real univ := by rw [fs_volume]; positivity
  have hc : Continuous (lap ψ) :=
    continuous_iff_continuousAt.mpr fun x => (lap_smooth (hs x)).continuousAt
  have hψ : Integrable (lap ψ) fs :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable h fs :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : |c| ≤ ε / 3 := by
    have hdiff : ∀ᵐ x ∂fs, ‖c - (lap ψ x + h x)‖ ≤ ε / 3 := by
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, ← hl x, add_sub_add_left_eq_sub]
      exact (hf x).le
    have ht := norm_integral_le_of_norm_le_const hdiff
    have hi₁ : Integrable (fun x => lap ψ x + h x) fs := hψ.add hi
    rw [integral_sub (integrable_const c) hi₁, integral_add hψ hi,
      fs_mean hs, hm, add_zero, sub_zero, integral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hv, mul_comm (fs.real univ)] at ht
    exact le_of_mul_le_mul_right ht hv
  intro C x
  rw [lap_sub_const]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hf x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hbound
  exact abs_lt.mpr ⟨by linarith only [he, hl x, h₂, h₃],
    by linarith only [he, hl x, h₁, h₄]⟩

end Levi.CP2.ConeMetric
