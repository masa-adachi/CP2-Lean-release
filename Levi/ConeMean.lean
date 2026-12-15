import Levi.ConeMaximum

/-!
# Global mean of the projective Laplacian

Assume solvability of the Poisson problem on smooth functions of mean
zero. Apply it to the mean of the Laplacian minus the Laplacian itself.
At the two extrema of the difference of the solutions the local maximum
principle gives the opposite inequalities for this constant.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped Manifold ContDiff

theorem lap_mean {f : P → ℝ} (hp : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs lap)
    (hf : ∀ x, SmoothScalarAt f x) (hd : ∀ x, SmoothScalarAt (lap f) x) :
    (∫ x, lap f x ∂fs) = 0 := by
  let c := (∫ x, lap f x ∂fs) / fs.real univ
  have hm : 0 < fs.real univ := by rw [fs_volume]; positivity
  have hs : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (lap f) := hd
  have hc : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (fun x => c - lap f x) :=
    contMDiff_const.sub hs
  have hi : Integrable (lap f) fs :=
    hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, c - lap f x ∂fs) = 0 := by
    rw [integral_sub (integrable_const c) hi, integral_const, smul_eq_mul, mul_comm]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hm.ne')
  obtain ⟨g,hg,hl⟩ := hp _ hc he
  have h (x : P) : lap g x = -(c - lap f x) := by
    simpa only [sub_zero] using hl 0 x
  have hf' : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f := hf
  have hu : (univ : Set P).Nonempty := ⟨point 0, mem_univ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn hu (hf'.continuous.sub hg.continuous).continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn hu (hg.continuous.sub hf'.continuous).continuousOn
  have h₁ := lap_max f g x (hf x) (hg x) (hx.isLocalMax (univ_mem : univ ∈ 𝓝 x))
  have h₂ := lap_max g f y (hg y) (hf y) (hy.isLocalMax (univ_mem : univ ∈ 𝓝 y))
  have hz : c = 0 := by linarith only [h₁,h₂,h x,h y]
  exact (div_eq_zero_iff.mp hz).resolve_right hm.ne'

end Levi.CP2.ConeMetric
