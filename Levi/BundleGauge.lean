import Levi.BundleRegular

/-!
# Compatibility of the canonical curvature

The logarithm of the norm of a nowhere vanishing holomorphic function has
closed holomorphic differential. On a cyclic projective overlap the two
potentials differ by a real multiple of precisely such a logarithm.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {f : X → ℂ}

theorem dc_re (hf : DifferentiableAt ℂ f x) :
    dc (fun y => (f y).re) x = fderiv ℝ f x := by
  have he := hf.hasFDerivAt.restrictScalars ℝ
  have hr := Complex.reCLM.hasFDerivAt.comp x he
  ext1 v
  rw [dc_apply,show fderiv ℝ (fun y => (f y).re) x = _ from hr.fderiv,he.fderiv]
  change ((fderiv ℂ f x v).re : ℂ) - Complex.I * ((fderiv ℂ f x (Complex.I • v)).re : ℂ)
    = fderiv ℂ f x v
  rw [map_smul,smul_eq_mul,Complex.I_mul_re,Complex.ofReal_neg,mul_neg,sub_neg_eq_add,mul_comm]
  exact Complex.re_add_im _

theorem dc_log_norm (hf : DifferentiableAt ℂ f x) (hn : f x ≠ 0) :
    dc (fun y => Real.log ‖f y‖) x = (f x)⁻¹ • fderiv ℝ f x := by
  let g (y : X) := Complex.log ((f x)⁻¹ * f y)
  have h1 : (f x)⁻¹ * f x ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hn]
    exact Complex.one_mem_slitPlane
  have hg : HasFDerivAt g ((f x)⁻¹ • fderiv ℂ f x) x := by
    simpa only [inv_mul_cancel₀ hn,inv_one,one_smul] using
      ((hf.hasFDerivAt.const_mul (f x)⁻¹).clog h1)
  have h : (fun y => Real.log ‖f y‖) =ᶠ[𝓝 x] fun y => Real.log ‖f x‖ + (g y).re := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with y hy
    unfold g
    rw [Complex.log_re,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero hn))
      (norm_ne_zero_iff.mpr hy),norm_inv,Real.log_inv]
    ring
  rw [dc_germ h,show dc (fun y => Real.log ‖f x‖ + (g y).re) x = dc (fun y => (g y).re) x by
    ext1 v
    rw [dc_apply,dc_apply,fderiv_const_add],dc_re hg.differentiableAt,
    (hg.restrictScalars ℝ).fderiv,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem dOne_dc_log_norm (hf : ContDiffAt ℂ 2 f x) (hn : f x ≠ 0) :
    dOne (dc (fun y => Real.log ‖f y‖)) x = 0 := by
  have he : dc (fun y => Real.log ‖f y‖) =ᶠ[𝓝 x] fun y => (f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually_ne hn] with y hy hny
    exact dc_log_norm (hy.differentiableAt (by norm_num)) hny
  have hr := hf.restrict_scalars ℝ
  have hdf := ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
  have hcf := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt x hcf).restrictScalars ℝ
  simp only [Function.comp_def] at hi
  rw [dOne_germ he,dOne,(hi.smul hdf.hasFDerivAt).fderiv]
  ext1 u
  ext1 v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [hr.isSymmSndFDerivAt (by simp) u v,(hcf.restrictScalars ℝ).fderiv]
  have hs (A : X →L[ℂ] ℂ) (w : X) : A.restrictScalars ℝ w = A w := rfl
  simp only [hs,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply]
  ring

theorem dOne_dc_germ {p q : X → ℝ} (he : p =ᶠ[𝓝 x] q) : dOne (dc p) x = dOne (dc q) x :=
  dOne_germ (he.eventuallyEq_nhds.mono fun _ h => dc_germ h)

theorem dOne_dc_add_mul {p q : X → ℝ} (hp : ContDiffAt ℝ ∞ p x)
    (hq : ContDiffAt ℝ ∞ q x) (k : ℝ) :
    dOne (dc (fun y => p y + k * q y)) x = dOne (dc p) x + k • dOne (dc q) x := by
  have he : dc (fun y => p y + k * q y) =ᶠ[𝓝 x] fun y => dc p y + k • dc q y := by
    filter_upwards [(hp.of_le (m := 1) (by simp)).eventually (by simp),
      (hq.of_le (m := 1) (by simp)).eventually (by simp)] with y h₁ h₂
    have hd := h₂.differentiableAt le_rfl
    rw [dc_add (h₁.differentiableAt le_rfl) (hd.const_mul k)]
    congr 1
    ext1 v
    rw [dc_apply, fderiv_const_mul hd]
    simp only [dc_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  have h₁ := (dc_smooth hp).differentiableAt (by simp)
  have h₂ := (dc_smooth hq).differentiableAt (by simp)
  rw [dOne_germ he,dOne,fderiv_add h₁ (h₂.const_smul k),fderiv_const_smul h₂]
  ext1 u
  ext1 v
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,smul_sub]
  abel

theorem dOne_dc_add_log_norm {p : X → ℝ} (hp : ContDiffAt ℝ ∞ p x)
    (hf : ContDiffAt ℂ ∞ f x) (hn : f x ≠ 0) (k : ℝ) :
    dOne (dc (fun y => p y + k * Real.log ‖f y‖)) x = dOne (dc p) x := by
  have hl : ContDiffAt ℝ ∞ (fun y => Real.log ‖f y‖) x :=
    ((hf.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have h2 : ContDiffAt ℂ 2 f x := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [dOne_dc_add_mul hp hl,dOne_dc_log_norm h2 hn]
  ext1 u
  ext1 v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply]
  rw [smul_zero,add_zero]

theorem rep_rotate (i : Fin 3) {z : PlanePair} (hz : z.1 ≠ 0) :
    rep (i+1) (rotateCoord z) = z.1⁻¹ • rep i z := by
  funext j
  have h : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  have h₁ : i+1+1 = i+2 := (show ∀ a : Fin 3, a+1+1 = a+2 by decide) i
  have h₂ : i+1+2 = i := (show ∀ a : Fin 3, a+1+2 = a by decide) i
  rcases h i j with h|h|h <;> subst j
  · rw [show rep (i+1) (rotateCoord z) i = (rotateCoord z).2 by
          simpa only [h₂] using rep_second (i+1) (rotateCoord z)]
    simp [rotateCoord]
  · simp [hz]
  · rw [show rep (i+1) (rotateCoord z) (i+2) = (rotateCoord z).1 by
          simpa only [h₁] using rep_first (i+1) (rotateCoord z)]
    simp [rotateCoord,div_eq_inv_mul]

theorem model_rotate (k : ℝ) (i : Fin 3) {z : PlanePair} (hz : z.1 ≠ 0) :
    model k (rep (i+1) (rotateCoord z)) = model k (rep i z) + k * Real.log ‖z.1‖ := by
  rw [rep_rotate i hz,model,model,weight_smul,Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (inv_ne_zero hz))) (weight_pos (rep_ne i z)).ne',
    Real.log_pow,norm_inv,Real.log_inv]
  push_cast
  ring

theorem logFrame_curvature {I : Type} {d : ℕ} {F : Form d} {B : Boxes P I} {i : I} {v : Vec}
    (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    dOne (canonical (twist d)) v = dOne (dc ((background h).b i ∘ point)) v := by
  obtain ⟨a,ha,hn,he⟩ := logFrame_germ h hv hi
  have hg : (background h).b i ∘ point =ᶠ[𝓝 v]
      fun w => model (twist d) w + (-1) * Real.log ‖a w‖ := by
    filter_upwards [he] with w hw
    change logFrame F (B.t i) (point w) = _
    rw [hw,model]
    ring
  rw [dOne_dc_germ hg,dOne_dc_add_log_norm (model_smooth _ hv) ha.contDiffAt hn]
  rfl

theorem chartForm_canonical (k : ℝ) (i : Fin 3) :
    chartForm (canonical k) i = dc (model k ∘ rep i) := by
  funext z
  exact (dc_pull (rep_analytic i z).differentiableAt
    ((model_smooth k (rep_ne i z)).differentiableAt (by simp))).symm

theorem canonical_compatible (k : ℝ) : Compatible (canonical k) := by
  intro i z hz u v
  have hr : ContDiffAt ℂ 2 rotateCoord z :=
    (contDiffAt_snd.div contDiffAt_fst hz).prodMk (contDiffAt_const.div contDiffAt_fst hz)
  have hs (j : Fin 3) (w : PlanePair) : ContDiffAt ℝ ∞ (model k ∘ rep j) w :=
    (model_smooth k (rep_ne j w)).comp w ((rep_analytic j w).contDiffAt.restrict_scalars ℝ)
  have hne := continuousAt_fst.eventually_ne hz
  have h₁ : pull rotateCoord (dc (model k ∘ rep (i+1))) =ᶠ[𝓝 z]
      dc ((model k ∘ rep (i+1)) ∘ rotateCoord) := by
    filter_upwards [hne] with w hw
    exact (dc_pull (rotate_diff w hw) ((hs _ _).differentiableAt (by simp))).symm
  have h₂ : (model k ∘ rep (i+1)) ∘ rotateCoord =ᶠ[𝓝 z]
      fun w => (model k ∘ rep i) w + k * Real.log ‖w.1‖ := by
    filter_upwards [hne] with w hw
    exact model_rotate k i hw
  rw [chartForm_canonical,chartForm_canonical,
    ← dOne_pull (hr.restrict_scalars ℝ) ((dc_smooth (hs _ _)).differentiableAt (by simp)),
    dOne_germ h₁, dOne_dc_germ h₂,dOne_dc_add_log_norm (hs i z) contDiffAt_fst hz]

end Levi.CP2.Bundle
