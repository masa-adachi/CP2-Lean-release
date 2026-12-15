import Levi.PenaltySequence
import Levi.EuclideanGraph

/-!
# Passing to the limit in the projective gradient norm

At a fixed nonzero lift, the squared gradient is a weighted sum of six
squares of evaluations of the real differential. This gives convergence
even when the limiting differential vanishes.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology

theorem grad_tendsto {v : Vec} {u : ℕ → P → ℝ} {f : P → ℝ}
    (hv : v ≠ 0) (hu : ∀ n, SmoothScalarAt (u n) (point v)) (hf : SmoothScalarAt f (point v))
    (ht : Tendsto (fun n => fderiv ℝ (u n ∘ point) v) atTop (𝓝 (fderiv ℝ (f ∘ point) v))) :
    Tendsto (fun n => grad (u n) (point v)) atTop (𝓝 (grad f (point v))) := by
  have he {g : P → ℝ} (hg : SmoothScalarAt g (point v)) (j : Fin 3) (a : ℂ) :
      fderiv ℝ (line g v j) 0 a =
        fderiv ℝ (g ∘ point) v (fderiv ℝ (axis v j) 0 a) := by
    have hd : DifferentiableAt ℝ (g ∘ point) (axis v j 0) := by
      rw [axis_zero]
      exact (smooth_lift hv hg).differentiableAt (by simp)
    change fderiv ℝ ((g ∘ point) ∘ axis v j) 0 a = _
    rw [fderiv_comp 0 hd ((axis_analytic v j 0).differentiableAt.restrictScalars ℝ),
      ContinuousLinearMap.comp_apply,axis_zero]
  have hs (j : Fin 3) (a : ℂ) : Tendsto (fun n => fderiv ℝ (line (u n) v j) 0 a)
      atTop (𝓝 (fderiv ℝ (line f v j) 0 a)) := by
    simp_rw [fun n => he (hu n) j a,he hf j a]
    exact (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ (axis v j) 0 a)).continuous.continuousAt.tendsto.comp ht
  have hq (j : Fin 3) : Tendsto (fun n => dirSq (line (u n) v j))
      atTop (𝓝 (dirSq (line f v j))) :=
    ((hs j 1).pow 2).add ((hs j Complex.I).pow 2)
  simp_rw [fun n => gradSqAt_eq (u n) hv (smooth_lift hv (hu n)),
    gradSqAt_eq f hv (smooth_lift hv hf)]
  exact ((tendsto_finset_sum Finset.univ (fun j _ => hq j)).const_mul (weight v)).sqrt

end Levi.CP2.ConeMetric
