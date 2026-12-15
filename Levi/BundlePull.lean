import Levi.BundleDefs

/-!
# Exterior derivative of a pulled-back complex covector

Antisymmetrization cancels the second derivative of the change of
coordinates. Thus only the first derivative of the chart occurs in the
operator norm bound for the exterior derivative.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X → Y} {a : One Y} {x : X}

theorem dOne_germ {a b : One X} (he : a =ᶠ[𝓝 x] b) : dOne a x = dOne b x := by
  rw [dOne,dOne,he.fderiv_eq]

theorem pull_smooth (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    ContDiffAt ℝ ∞ (pull f a) x :=
  (ha.comp x hf).clm_comp (hf.fderiv_right (by simp))

theorem pull_le (f : X → Y) (a : One Y) (x : X) :
    ‖pull f a x‖ ≤ ‖a (f x)‖ * ‖fderiv ℝ f x‖ :=
  (a (f x)).opNorm_comp_le _

theorem dOne_pull (hf : ContDiffAt ℝ 2 f x) (ha : DifferentiableAt ℝ a (f x)) (u v : X) :
    dOne (pull f a) x u v = dOne a (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hdf := hf.differentiableAt (by simp)
  have hdf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := ((ha.hasFDerivAt.comp x hdf.hasFDerivAt).clm_comp hdf'.hasFDerivAt).fderiv
  have he (w z : X) : fderiv ℝ (pull f a) x w z =
      a (f x) (fderiv ℝ (fderiv ℝ f) x w z) +
      fderiv ℝ a (f x) (fderiv ℝ f x w) (fderiv ℝ f x z) := by
    exact DFunLike.congr_fun (DFunLike.congr_fun h w) z
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,he]
  rw [hf.isSymmSndFDerivAt (by simp) u v,add_sub_add_left_eq_sub]

theorem dOne_pull_le (hf : ContDiffAt ℝ 2 f x) (ha : DifferentiableAt ℝ a (f x)) :
    ‖dOne (pull f a) x‖ ≤ ‖dOne a (f x)‖ * ‖fderiv ℝ f x‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [dOne_pull hf ha]
  calc
    _ ≤ ‖dOne a (f x)‖ * ‖fderiv ℝ f x u‖ * ‖fderiv ℝ f x v‖ :=
      (dOne a (f x)).le_opNorm₂ _ _
    _ ≤ ‖dOne a (f x)‖ * (‖fderiv ℝ f x‖ * ‖u‖) * (‖fderiv ℝ f x‖ * ‖v‖) := by
      gcongr <;> exact (fderiv ℝ f x).le_opNorm _
    _ = _ := by ring

end Levi.CP2.Bundle
