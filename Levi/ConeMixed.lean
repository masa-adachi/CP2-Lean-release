import Levi.ConeProduct
import Levi.ConeCharts
import Levi.ConeScaling

/-!
# The mixed first-order term on the projective plane

As the homogeneous representative changes, both differentials on each
complex line transform by the same rotation and dilation. The cone
weight cancels the resulting squared dilation. Only differentiability
at a point is needed for the change of representative.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.FlowBox
open scoped ContDiff

variable {v : Vec} {c : ℂ} {f : P → ℝ} {t : P → ℂ}

def mixed (t : P → ℂ) (f : P → ℝ) (x : P) := mixedAt t f (liftP x)

private theorem linear_pair (L M : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L w * M w + L (Complex.I * w) * M (Complex.I * w) =
      ‖w‖^2 * (L 1 * M 1 + L Complex.I * M Complex.I) := by
  have expand (A : ℂ →L[ℝ] ℝ) (z : ℂ) : A z = z.re * A 1 + z.im * A Complex.I := by
    calc
      A z = A (z.re • (1 : ℂ) + z.im • Complex.I) := by
        simp only [Complex.real_smul,mul_one,Complex.re_add_im]
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [expand L w,expand M w,expand L (Complex.I * w),expand M (Complex.I * w),
    Complex.I_mul_re,Complex.I_mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem line_fderiv_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : P → Y} (hv : v ≠ 0) (hc : c ≠ 0) (hu : DifferentiableAt ℝ (u ∘ point) v)
    (j : Fin 3) (w : ℂ) :
    fderiv ℝ (line u (c • v) j) 0 w = fderiv ℝ (line u v j) 0 (w * c⁻¹) := by
  let g := fun z : ℂ => c⁻¹ * z
  have hg : HasDerivAt g c⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹
  have h₀ : g 0 = 0 := mul_zero _
  have hl : DifferentiableAt ℝ (line u v j) (g 0) :=
    DifferentiableAt.comp (f := axis v j) (g := u ∘ point) _ (by simpa [h₀] using hu)
      ((axis_analytic v j _).differentiableAt.restrictScalars ℝ)
  rw [(line_smul_germ u hv hc j).fderiv_eq]
  have hh := hl.hasFDerivAt.comp 0 (hg.hasFDerivAt.restrictScalars ℝ)
  have he : fderiv ℝ (line u v j ∘ g) 0 w =
      fderiv ℝ (line u v j) (g 0) (w * c⁻¹) := DFunLike.congr_fun hh.fderiv w
  rw [h₀] at he
  exact he

theorem mixedAt_smul (hv : v ≠ 0) (hc : c ≠ 0)
    (hf : DifferentiableAt ℝ (f ∘ point) v) (ht : DifferentiableAt ℝ (t ∘ point) v) :
    mixedAt t f (c • v) = mixedAt t f v := by
  apply ContinuousLinearMap.ext
  intro L
  simp only [mixedAt,mixedAxis,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.apply_apply,smul_eq_mul]
  apply weight_sum_smul v hc
  intro j
  simp only [line_fderiv_smul hv hc hf,line_fderiv_smul hv hc ht,one_mul]
  exact linear_pair (fderiv ℝ (line f v j) 0) (L.comp (fderiv ℝ (line t v j) 0)) c⁻¹

theorem mixedAt_eq (hv : v ≠ 0) (hf : DifferentiableAt ℝ (f ∘ point) v)
    (ht : DifferentiableAt ℝ (t ∘ point) v) : mixed t f (point v) = mixedAt t f v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [mixed,he,mixedAt_smul hv hc hf ht]

theorem mixed_cont {x : P} {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d} {i : I}
    (h : Presents F B) (hi : x ∈ (B.e i).source) (hf : SmoothScalarAt f x) :
    ContinuousAt (mixed (B.t i) f) x := by
  apply descend_cont
  rintro w hw rfl
  have hs := smooth_lift hw hf
  have ha := analytic_t h hw hi
  apply (mixedAt_continuousAt hs ha).congr
  filter_upwards [continuousAt_id.eventually_ne (show id w ≠ 0 from hw),
    (hs.of_le (m := 1) (by simp)).eventually (by simp),ha.eventually_analyticAt] with y hy hyf hyt
  exact (mixedAt_eq (v := y) hy (hyf.differentiableAt le_rfl)
    (hyt.differentiableAt.restrictScalars ℝ)).symm

end Levi.CP2.ConeMetric
