import Levi.BundleDensity
import Levi.FlatCalculus

/-!
# Trace of the scalar curvature on the coordinate axes

On the plane spanned by u and iu the imaginary part of d(dc L)
is the sum of the two real directional second derivatives of L.
-/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric Levi.Transverse
open scoped ContDiff

theorem dOne_dc_axis {L : Vec → ℝ} {v : Vec} (hL : ContDiffAt ℝ ∞ L v) (u : Vec) :
    (dOne (dc L) v u (Complex.I • u)).im =
      along u (along u L) v + along (Complex.I • u) (along (Complex.I • u) L) v := by
  have hd := (dc_smooth hL).differentiableAt (by simp)
  have he (s t : Vec) : (fderiv ℝ (dc L) v s t).im =
      fderiv ℝ (fun x => (dc L x t).im) v s := by
    have h := (Complex.imCLM.hasFDerivAt.comp v
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const t v))).fderiv
    change _ = fderiv ℝ (Complex.imCLM ∘ fun x => dc L x t) v s
    rw [h]
    simp
  have hu : (fun x => (dc L x (Complex.I • u)).im) = along u L := by
    funext x
    simp [dc_apply,along,← mul_smul]
  have hv : (fun x => (dc L x u).im) = fun x => -(along (Complex.I • u) L x) := by
    funext x
    simp [dc_apply,along]
  rw [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply,
    Complex.sub_im,he,he,hu,hv,fderiv_neg,ContinuousLinearMap.neg_apply,sub_neg_eq_add]
  rfl

theorem trace_dc {L : Vec → ℝ} {v : Vec} (hL : ContDiffAt ℝ ∞ L v) :
    traceDef (fun u w => dOne (dc L) v u w) =
      ∑ i : Fin 3, planarLap (L ∘ axis v i) 0 := by
  have hi (i : Fin 3) : Complex.I • eps i = Pi.single i Complex.I := by
    funext j
    simp [eps,Pi.single_apply]
  change _ = flatLap L v
  rw [flatLap_eq hL,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dOne_dc_axis hL,hi]
  rfl

end Levi.CP2.Bundle
