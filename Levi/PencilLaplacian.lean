import Levi.PencilMixed
import Levi.DiskCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Relating the real and complex cone equations

The comparison argument uses the ordinary Laplacian, while the variation
identity uses Wirtinger derivatives. Their factor of four is essential for
the curvature normalization.
-/
noncomputable section
namespace Levi.ConePencil
open Complex Filter Topology Levi.Transverse
open scoped ContDiff

theorem dbar_dz_real {u : ℂ → ℝ} {w : ℂ} (hu : ContDiffAt ℝ 2 u w) :
    dbar (dz (fun z => (u z : ℂ))) w = (planarLap u w : ℂ) / 4 := by
  have hs := hu.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have h (v : ℂ) := hd.clm_apply (hasFDerivAt_const v w)
  have hc (v : ℂ) := ofRealCLM.hasFDerivAt.comp w (h v)
  have he := (((hc 1).sub ((hc I).const_mul I)).mul_const ((2:ℂ)⁻¹))
  have hw (v a : ℂ) :
      fderiv ℝ (fun z => fderiv ℝ u z v) w a = fderiv ℝ (fderiv ℝ u) w a v := by
    rw [(h v).fderiv]
    simp
  have hdz : dz (fun z => (u z : ℂ)) =ᶠ[𝓝 w]
      fun z => ((fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)) * (2:ℂ)⁻¹ := by
    filter_upwards [hu.eventually (by simp)] with z hz
    have hh := (ofRealCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change dz (ofRealCLM ∘ u) z = _
    rw [dz,hh,div_eq_mul_inv]
    rfl
  rw [dbar_congr hdz,dbar,planarLap,hw,hw]
  have hd' := he.fderiv
  simp only [Function.comp_def,ofRealCLM_apply] at hd'
  rw [hd']
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply,ofRealCLM_apply,ofReal_add,smul_eq_mul,map_zero,zero_add]
  rw [hs I 1]
  ring_nf
  rw [I_sq]
  ring

/-- Equation (3), valid even at zeros of P. -/
theorem equation_3 {U : ℂ × ℂ → ℝ} {z w P : ℂ}
    (hu : ContDiffAt ℝ 2 (fun v => U (z,v)) w)
    (he : planarLap (fun v => U (z,v)) w =
      4 * ‖P‖^2 * Real.exp (2 * U (z,w))) :
    dbar (fiberU U z) w = ↑(‖P‖^2 * Real.exp (2 * U (z,w))) := by
  unfold fiberU
  rw [dbar_dz_real hu,he]
  push_cast
  ring

/-- Recover the curvature equation for the original density off the divisor. -/
theorem log_density_lap {P : ℂ → ℂ} {u : ℂ → ℝ} {w : ℂ}
    (hp : AnalyticAt ℂ P w) (hn : P w ≠ 0) (hu : ContDiffAt ℝ ∞ u w)
    (he : planarLap u w = 4 * ‖P w‖^2 * Real.exp (2 * u w)) :
    planarLap (fun v => Real.log (‖P v‖ * Real.exp (u v))) w =
      4 * (‖P w‖ * Real.exp (u w))^2 := by
  have hm : ContDiffAt ℝ ∞ (fun v => Real.log ‖P v‖) w :=
    ((hp.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have h₀ : planarLap (fun _ => 0) w = 0 := by simp [planarLap]
  have hg : (fun v => Real.log (‖P v‖ * Real.exp (u v))) =ᶠ[𝓝 w]
      fun v => u v - (0 - Real.log ‖P v‖) := by
    filter_upwards [hp.continuousAt.eventually_ne hn] with v hv
    rw [Real.log_mul (norm_ne_zero_iff.mpr hv) (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [planarLap_congr hg,planarLap_sub hu (contDiffAt_const.sub hm),
    planarLap_sub contDiffAt_const hm,h₀,planarLap_log_norm hp hn,he,two_mul,Real.exp_add]
  ring

end Levi.ConePencil
