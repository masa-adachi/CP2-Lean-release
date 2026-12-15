import Levi.ConeCharts
import Levi.ConeProduct
import Levi.ConeSmooth
import Levi.ConeScaling

/-!
# Scalar chain rule and continuity of the projective gradient norm

Differentiate the real composition twice along each complex axis.
Continuity of the norm uses its expression on the cone, where a
first-order comparison suffices at neighboring points.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff Manifold

variable {F g h : ℝ → ℝ} {f : P → ℝ} {x : P}

private theorem planar_real_comp (hF : ∀ t, HasDerivAt F (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {u : ℂ → ℝ} (hu : ContDiffAt ℝ ∞ u 0) :
    planarLap (F ∘ u) 0 = planarLap u 0 * g (u 0) + h (u 0) * dirSq u := by
  have hs (a : ℂ) : fderiv ℝ (fun z => fderiv ℝ (F ∘ u) z a) 0 a =
      fderiv ℝ (fun z => fderiv ℝ u z a) 0 a * g (u 0) +
        h (u 0) * (fderiv ℝ u 0 a)^2 := by
    have he : (fun z => fderiv ℝ (F ∘ u) z a) =ᶠ[𝓝 0]
        fun z => (g ∘ u) z * fderiv ℝ u z a := by
      filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      rw [((hF _).comp_hasFDerivAt z (hz.differentiableAt le_rfl).hasFDerivAt).fderiv]
      rfl
    have hd := (hg _).comp_hasFDerivAt 0 (hu.differentiableAt (by simp)).hasFDerivAt
    have ha : DifferentiableAt ℝ (fun z => fderiv ℝ u z a) 0 :=
      ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    rw [he.fderiv_eq,fderiv_mul hd.differentiableAt ha,hd.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Function.comp_apply]
    ring
  rw [planarLap,hs,hs,planarLap,dirSq]
  ring

theorem lap_real_comp (hF : ∀ t, HasDerivAt F (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hf : SmoothScalarAt f x) :
    lap (F ∘ f) x = lap f x * g (f x) + h (f x) * (grad f x)^2 := by
  have hf' : SmoothScalarAt f (point (liftP x)) := by rwa [point_liftP]
  have hs (j : Fin 3) : planarLap (line (F ∘ f) (liftP x) j) 0 =
      planarLap (line f (liftP x) j) 0 * g (f x) + h (f x) * dirSq (line f (liftP x) j) := by
    simpa only [line_zero,point_liftP] using
      planar_real_comp hF hg (line_smooth (liftP_ne x) hf' j)
  unfold lap lapAt grad
  rw [Real.sq_sqrt (gradSqAt_nonneg _ _),gradSqAt]
  simp only [hs,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

/-- At a differentiability point the lifted formula already determines
the gradient norm, irrespective of the selected representative. -/
theorem grad_eq_of_differentiable {v : Vec} (hv : v ≠ 0)
    (hd : DifferentiableAt ℝ (f ∘ point) v) :
    grad f (point v) = Real.sqrt (gradSqAt f v) := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [grad,he]
  apply congrArg Real.sqrt
  unfold gradSqAt
  apply weight_sum_smul v hc
  intro j
  let r (z : ℂ) := c⁻¹ * z
  have hr : HasDerivAt r c⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹
  have h₀ : r 0 = 0 := mul_zero _
  have hu : DifferentiableAt ℝ (line f v j) (r 0) :=
    DifferentiableAt.comp (f := axis v j) (g := f ∘ point) (r 0)
      (by simpa [h₀] using hd) ((axis_analytic v j _).differentiableAt.restrictScalars ℝ)
  let L := fderiv ℝ (line f v j) 0
  have hs (a : ℂ) : fderiv ℝ (line f (c • v) j) 0 a = L (a * c⁻¹) := by
    rw [(line_smul_germ f hv hc j).fderiv_eq]
    have hm : fderiv ℝ (line f v j ∘ r) 0 a =
        fderiv ℝ (line f v j) (r 0) (a * c⁻¹) :=
      DFunLike.congr_fun (hu.hasFDerivAt.comp 0 (hr.hasFDerivAt.restrictScalars ℝ)).fderiv a
    rw [h₀] at hm
    exact hm
  have hp (z : ℂ) : L z = z.re * L 1 + z.im * L Complex.I := by
    calc
      L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := by
        simp only [Complex.real_smul,mul_one,Complex.re_add_im]
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [dirSq,hs,hs,one_mul,hp,hp (Complex.I * c⁻¹),Complex.I_mul_re,Complex.I_mul_im,
    Complex.sq_norm,Complex.normSq_apply,dirSq]
  unfold L
  ring

theorem grad_cont (hf : SmoothScalarAt f x) : ContinuousAt (grad f) x := by
  apply descend_cont
  intro v hv he
  have hs := smooth_lift hv (show SmoothScalarAt f (point v) from he.symm ▸ hf)
  apply (gradSqAt_smooth hs).continuousAt.sqrt.congr
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
    (hs.of_le (m := 1) (by simp)).eventually (by simp)] with w hw hd
  exact (grad_eq_of_differentiable (show w ≠ 0 from hw) (hd.differentiableAt le_rfl)).symm

end Levi.CP2.ConeMetric
