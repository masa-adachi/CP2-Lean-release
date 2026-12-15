import Levi.ConeMetric

/-!
# The logarithmic potential for the homogeneous weight

On a coordinate line the weight is the squared norm of a translated
complex coordinate plus a constant. Taking both real derivatives and
then the trace over the three complex axes gives the normalization 8.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse
open scoped ContDiff RealInnerProductSpace

theorem lap_const_mul {f : ℂ → ℝ} {z : ℂ} (c : ℝ) (h : ContDiffAt ℝ ∞ f z) :
    planarLap (fun w => c * f w) z = c * planarLap f z := by
  have hd (u : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ (fun w => c * f w) y u) z u =
        c * fderiv ℝ (fun y => fderiv ℝ f y u) z u := by
    have he : (fun y => fderiv ℝ (fun w => c * f w) y u) =ᶠ[𝓝 z]
        (fun y => c * fderiv ℝ f y u) := by
      filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
      rw [fderiv_const_mul (hy.differentiableAt le_rfl)]
      rfl
    have hu : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) z :=
      ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [he.fderiv_eq,fderiv_const_mul hu]
    rfl
  unfold planarLap
  rw [hd,hd,mul_add]

private theorem log_second (a u : ℂ) (b : ℝ) (hn : b + ‖a‖^2 ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => Real.log (b + ‖a + z‖^2)) y u) 0 u =
      2 * (b + ‖a‖^2)⁻¹ * ‖u‖^2 - 4 * ((b + ‖a‖^2)^2)⁻¹ * ⟪a,u⟫^2 := by
  have ha (x : ℂ) : HasFDerivAt (fun z => a + z) (ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_add a
  have h0 := (ha 0).norm_sq.const_add b
  have hn' : b + ‖a + 0‖^2 ≠ 0 := by simpa using hn
  have he : (fun y => fderiv ℝ (fun z => Real.log (b + ‖a + z‖^2)) y u) =ᶠ[𝓝 (0:ℂ)]
      (fun y => (b + ‖a + y‖^2)⁻¹ * (2 * ⟪a + y,u⟫)) := by
    filter_upwards [h0.continuousAt.eventually_ne hn'] with y hy
    rw [(((ha y).norm_sq.const_add b).log hy).fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,two_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,innerSL_apply,ContinuousLinearMap.id_apply,two_mul]
  have hi := (hasDerivAt_inv hn').comp_hasFDerivAt 0 h0
  have h1 := ((ha 0).inner ℝ (hasFDerivAt_const u 0)).const_mul 2
  have hh := hi.mul h1
  rw [he.fderiv_eq]
  simp only [Function.comp_def] at hh
  rw [hh.fderiv]
  simp [fderivInnerCLM_apply,real_inner_self_eq_norm_sq, two_smul]
  ring

private theorem lap_translate (a : ℂ) (b : ℝ) (hn : b + ‖a‖^2 ≠ 0) :
    planarLap (fun z => Real.log (b + ‖a + z‖^2)) 0 =
      4 * (b + ‖a‖^2)⁻¹ - 4 * ((b + ‖a‖^2)^2)⁻¹ * ‖a‖^2 := by
  have hr : ⟪a,(1:ℂ)⟫ = a.re := by
    change ((1:ℂ) * (starRingEnd ℂ) a).re = _
    simp
  have hi : ⟪a,Complex.I⟫ = a.im := by
    change (Complex.I * (starRingEnd ℂ) a).re = _
    simp
  unfold planarLap
  rw [log_second _ _ _ hn, log_second _ _ _ hn,hr,hi,norm_one,Complex.norm_I,
    Complex.sq_norm a,Complex.normSq_apply]
  ring

private theorem axis_weight (v : Vec) (j : Fin 3) (z : ℂ) :
    weight (axis v j z) = weight v - ‖v j‖^2 + ‖v j + z‖^2 := by
  unfold weight
  have h : (∑ i : Fin 3, ‖axis v j z i‖^2 - ∑ i : Fin 3, ‖v i‖^2) =
      ‖v j + z‖^2 - ‖v j‖^2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [axis]
    · intro i _ hij
      simp [axis,Pi.single_eq_of_ne hij]
    · simp
  linarith

theorem axis_weight_lap {v : Vec} (hv : v ≠ 0) (j : Fin 3) :
    planarLap (fun z => Real.log (weight (axis v j z))) 0 =
      4 * (weight v)⁻¹ - 4 * ((weight v)^2)⁻¹ * ‖v j‖^2 := by
  simp_rw [axis_weight]
  rw [lap_translate,sub_add_cancel]
  simpa using (weight_pos hv).ne'

theorem weight_lap {v : Vec} (hv : v ≠ 0) :
    weight v * ∑ j : Fin 3, planarLap (fun z => Real.log (weight (axis v j z))) 0 = 8 := by
  have hn := (weight_pos hv).ne'
  simp_rw [axis_weight_lap hv]
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum,
    show (∑ j : Fin 3, ‖v j‖^2) = weight v from rfl]
  norm_num
  field_simp
  ring

end Levi.CP2.ConeMetric
