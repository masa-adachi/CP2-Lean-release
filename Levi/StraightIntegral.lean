import Levi.StraightDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration and time rescaling on the path space

A path is extended constantly at the two endpoints for the fundamental
theorem of calculus. Its primitive starts at zero and has operator norm
at most one in the uniform norm.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology MeasureTheory
open scoped unitInterval

private def extendTime (u : Paths) (t : ℝ) : PlanePair := u (projIcc 0 1 zero_le_one t)

private theorem extendTime_cont (u : Paths) : Continuous (extendTime u) :=
  u.continuous.comp continuous_projIcc

private def intPath (u : Paths) (t : ℝ) := ∫ x in (0:ℝ)..t, extendTime u x

private theorem intPath_deriv (u : Paths) (t : ℝ) :
    HasDerivAt (intPath u) (extendTime u t) t := by
  have h := extendTime_cont u
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private def primLinear : Paths →ₗ[ℂ] Paths where
  toFun u := ⟨intPath u ∘ Subtype.val,
    (continuous_iff_continuousAt.mpr fun t => (intPath_deriv u t).continuousAt).comp
      continuous_subtype_val⟩
  map_add' u v := by
    ext1 t
    exact intervalIntegral.integral_add ((extendTime_cont u).intervalIntegrable 0 t.val)
      ((extendTime_cont v).intervalIntegrable 0 t.val)
  map_smul' a u := by
    ext1 t
    exact intervalIntegral.integral_smul (a := 0) (b := t.val) (μ := volume) a (extendTime u)

private theorem prim_bound (u : Paths) : ‖primLinear u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  apply ((primLinear u).norm_le (norm_nonneg u)).mpr
  intro t
  change ‖∫ x in (0:ℝ)..t.val, extendTime u x‖ ≤ ‖u‖
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
    (fun _ _ => u.norm_coe_le_norm _)).trans
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

def prim : Paths →L[ℂ] Paths := primLinear.mkContinuous 1 prim_bound

theorem prim_apply (u : Paths) (s : I) :
    prim u s = ∫ x in (0:ℝ)..s.val, u (projIcc 0 1 zero_le_one x) := rfl

theorem prim_norm_le (u : Paths) : ‖prim u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using prim_bound u

@[simp] theorem prim_zero (u : Paths) : prim u 0 = 0 := by
  rw [prim_apply]
  exact intervalIntegral.integral_same

theorem prim_deriv (u : Paths) (s : I) :
    HasDerivWithinAt (fun t : ℝ => prim u (Set.projIcc (0:ℝ) 1 zero_le_one t))
      (u s) (Set.Icc 0 1) s.val := by
  have h := intPath_deriv u s.val
  rw [show extendTime u s.val = u s by simp [extendTime]] at h
  apply h.hasDerivWithinAt.congr
  · intro t ht
    rw [projIcc_of_mem zero_le_one ht]
    rfl
  · rw [projIcc_val]
    rfl

theorem time_mul_cont : Continuous (fun p : I × I => p.1 * p.2) :=
  continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd))

def dilate (s : I) (u : Paths) : Paths :=
  ⟨fun t => u (s * t), u.continuous.comp (time_mul_cont.comp (continuous_const.prodMk continuous_id))⟩

theorem dilate_apply (s : I) (u : Paths) (t : I) : dilate s u t = u (s * t) := rfl

theorem dilate_cont (u : Paths) : Continuous (fun s : I => dilate s u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact u.continuous.comp time_mul_cont

@[simp] theorem dilate_one (u : Paths) : dilate 1 u = u := by
  ext1 t
  rw [dilate_apply,one_mul]

theorem prim_dilate (s : I) (u : Paths) :
    dilate s (prim u) = (s.val : ℂ) • prim (dilate s u) := by
  ext1 t
  change intPath u (s.val * t.val) = (s.val : ℂ) • intPath (dilate s u) t.val
  have he : intPath (dilate s u) t.val =
      ∫ x in (0:ℝ)..t.val, extendTime u (s.val * x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans t.property.2⟩
    rw [extendTime,projIcc_of_mem zero_le_one hx',dilate_apply]
    exact congrArg u (projIcc_val zero_le_one (s * (⟨x,hx'⟩ : I))).symm
  rw [he,Complex.coe_smul,intervalIntegral.smul_integral_comp_mul_left,mul_zero]
  rfl

end Levi.CP2.Bundle
