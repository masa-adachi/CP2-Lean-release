import Levi.PencilProjective
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Comparing contact coefficients on overlapping charts

In §6 the fiber coordinate may depend on both variables. We pull back
the target form by (z,w) ↦ (Z(z),W(z,w)) and then multiply it by a
holomorphic unit g. The source and target densities agree as lengths
on the fixed fiber. A simple zero lets us compare the regularized log
densities through the zero by continuity. Differentiating the pullback
identities gives the transformation law for the actual coefficient (7).
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex
open scoped ContDiff

variable {p : ℂ × ℂ} {Z : ℂ → ℂ} {W g : ℂ × ℂ → ℂ} {F G : MetricFamily}

/-- Base and fiber coordinate change. -/
def fiberChart (Z : ℂ → ℂ) (W : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := (Z x.1, W x)

/-- The vertical coefficient of the pulled-back target form. -/
def pullVertical (G : MetricFamily) (Z : ℂ → ℂ) (W : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :=
  G.P (fiberChart Z W x) * fderiv ℂ W x (0,1)

/-- The horizontal coefficient includes motion of the fiber coordinate. -/
def pullHorizontal (G : MetricFamily) (Z : ℂ → ℂ) (W : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :=
  G.P (fiberChart Z W x) * fderiv ℂ W x (1,0) + G.Q (fiberChart Z W x) * deriv Z x.1

/-- The source chart and the target chart represent the same metric
and form near a simple contact. Density compatibility is required only
on the punctured fiber. The unit may vary in both coordinates. -/
structure ChartTransition (F G : MetricFamily) (p : ℂ × ℂ)
    (Z : ℂ → ℂ) (W g : ℂ × ℂ → ℂ) : Prop where
  base : AnalyticAt ℂ Z p.1
  fiber : AnalyticAt ℂ W p
  unit : AnalyticAt ℂ g p
  base_ne : deriv Z p.1 ≠ 0
  fiber_ne : fderiv ℂ W p (0,1) ≠ 0
  unit_ne : g p ≠ 0
  targetP : DifferentiableAt ℂ G.P (Z p.1, W p)
  targetQ : DifferentiableAt ℂ G.Q (Z p.1, W p)
  sourceU : DifferentiableAt ℝ F.U p
  targetU : DifferentiableAt ℝ G.U (Z p.1, W p)
  vertical : F.P =ᶠ[𝓝 p] fun x => g x * pullVertical G Z W x
  horizontal : F.Q =ᶠ[𝓝 p] fun x => g x * pullHorizontal G Z W x
  contact : F.P p = 0
  simple : fderiv ℂ F.P p (0,1) ≠ 0
  density : ∀ᶠ v in 𝓝[≠] p.2, F.ρ p.1 v =
    G.ρ (Z p.1) (W (p.1,v)) * ‖fderiv ℂ W (p.1,v) (0,1)‖

/-- The directional expression used for the exceptional chart is exactly
the vertical Wirtinger derivative used for a moving root. -/
theorem metricDerivative_fiberU {u : ℂ × ℂ → ℝ} (hu : DifferentiableAt ℝ u p) :
    metricDerivative u p = fiberU u p.1 p.2 := by
  have hv := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd (a : ℂ) : fderiv ℝ (fun t => (u (p.1,t) : ℂ)) p.2 a =
      ↑(fderiv ℝ u p (0,a)) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp p.2 (hu.hasFDerivAt.comp p.2 hv)).fderiv a
  rw [metricDerivative, fiberU, dz, hd, hd]

theorem moving_frame {s : ℂ → ℂ} (hs : s p.1 = p.2) (hp : DifferentiableAt ℂ F.P p)
    (hq : DifferentiableAt ℂ F.Q p) (hu : DifferentiableAt ℝ F.U p) :
    (F.root s).B p.1 = frameCoeff F.P F.Q F.U p := by
  have he : (F.root s).graph p.1 = p := Prod.ext rfl hs
  have hz := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hw := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have e₁ : deriv (fun t => F.P (t,p.2)) p.1 = fderiv ℂ F.P p (1,0) :=
    (hp.hasFDerivAt.comp_hasDerivAt p.1 hz).deriv
  have e₂ : deriv (fun t => F.P (p.1,t)) p.2 = fderiv ℂ F.P p (0,1) :=
    (hp.hasFDerivAt.comp_hasDerivAt p.2 hw).deriv
  have e₃ : deriv (fun t => F.Q (p.1,t)) p.2 = fderiv ℂ F.Q p (0,1) :=
    (hq.hasFDerivAt.comp_hasDerivAt p.2 hw).deriv
  unfold MovingRoot.B
  rw [he,frameCoeff,metricDerivative_fiberU hu]
  change coeff (F.Q p) (deriv (fun t => F.P (t,p.2)) p.1 -
    deriv (fun t => F.Q (p.1,t)) p.2) (deriv (fun t => F.P (p.1,t)) p.2)
    (fiberU F.U p.1 p.2) = _
  rw [e₁,e₂,e₃]

namespace ChartTransition
variable (h : ChartTransition F G p Z W g)

include h

theorem target_root : G.P (Z p.1,W p) = 0 := by
  have hz := h.contact
  rw [h.vertical.eq_of_nhds, pullVertical] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h.unit_ne)).resolve_right h.fiber_ne

private theorem chart_diff : DifferentiableAt ℂ (fiberChart Z W) p :=
  (h.base.differentiableAt.comp p differentiableAt_fst).prodMk h.fiber.differentiableAt

private theorem W_diff (v : ℂ × ℂ) :
    DifferentiableAt ℂ (fun x => fderiv ℂ W x v) p :=
  (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fiber.fderiv).differentiableAt

private theorem dZ : DifferentiableAt ℂ (fun x : ℂ × ℂ => deriv Z x.1) p :=
  h.base.deriv.differentiableAt.comp p differentiableAt_fst

private theorem pullP_diff : DifferentiableAt ℂ (pullVertical G Z W) p :=
  (h.targetP.comp (f := fiberChart Z W) p h.chart_diff).mul (h.W_diff (0,1))

private theorem pullQ_diff : DifferentiableAt ℂ (pullHorizontal G Z W) p :=
  ((h.targetP.comp (f := fiberChart Z W) p h.chart_diff).mul (h.W_diff (1,0))).add
    ((h.targetQ.comp (f := fiberChart Z W) p h.chart_diff).mul h.dZ)

theorem sourceP : DifferentiableAt ℂ F.P p :=
  (h.unit.differentiableAt.mul h.pullP_diff).congr_of_eventuallyEq h.vertical

theorem sourceQ : DifferentiableAt ℂ F.Q p :=
  (h.unit.differentiableAt.mul h.pullQ_diff).congr_of_eventuallyEq h.horizontal

private theorem dchart (a b : ℂ) :
    fderiv ℂ (fiberChart Z W) p (a,b) = (a * deriv Z p.1, fderiv ℂ W p (a,b)) := by
  have hd := (h.base.differentiableAt.hasDerivAt.comp_hasFDerivAt p
    hasFDerivAt_fst).prodMk h.fiber.differentiableAt.hasFDerivAt
  rw [mul_comm a]
  exact DFunLike.congr_fun hd.fderiv (a,b)

private theorem dcomp {A : ℂ × ℂ → ℂ} (ha : DifferentiableAt ℂ A (Z p.1, W p)) (a b : ℂ) :
    fderiv ℂ (A ∘ fiberChart Z W) p (a,b) =
      a * deriv Z p.1 * fderiv ℂ A (Z p.1,W p) (1,0) +
      fderiv ℂ W p (a,b) * fderiv ℂ A (Z p.1,W p) (0,1) := by
  rw [fderiv_comp p ha h.chart_diff, ContinuousLinearMap.comp_apply, h.dchart]
  have he (x y : ℂ) : (x,y) = x • ((1,0) : ℂ × ℂ) + y • ((0,1) : ℂ × ℂ) := by simp
  rw [he (a * _) _,map_add,map_smul,map_smul]
  rfl

/-- At a zero, differentiation of P and Q cancels the motion in W_z. -/
theorem jet :
    pullHorizontal G Z W p = G.Q (Z p.1,W p) * deriv Z p.1 ∧
    fderiv ℂ (pullVertical G Z W) p (0,1) =
      fderiv ℂ G.P (Z p.1,W p) (0,1) * fderiv ℂ W p (0,1)^2 ∧
    fderiv ℂ (pullVertical G Z W) p (1,0) - fderiv ℂ (pullHorizontal G Z W) p (0,1) =
      (fderiv ℂ G.P (Z p.1,W p) (1,0) - fderiv ℂ G.Q (Z p.1,W p) (0,1)) *
        deriv Z p.1 * fderiv ℂ W p (0,1) := by
  have hP := h.targetP.comp (f := fiberChart Z W) p h.chart_diff
  have hQ := h.targetQ.comp (f := fiberChart Z W) p h.chart_diff
  have hd : fderiv ℂ (fun x : ℂ × ℂ => deriv Z x.1) p (0,1) = 0 := by
    have hd := h.base.deriv.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst
    exact (DFunLike.congr_fun hd.fderiv (0,1)).trans (map_zero (fderiv ℂ (deriv Z) p.1))
  have hz : (G.P ∘ fiberChart Z W) p = 0 := h.target_root
  have hw (a : ℂ × ℂ) := h.W_diff a
  have he : pullHorizontal G Z W p = G.Q (Z p.1,W p) * deriv Z p.1 := by
    simp [pullHorizontal,fiberChart,h.target_root]
  refine ⟨he,?_⟩
  have h₁ : fderiv ℂ (pullVertical G Z W) p = _ :=
    (hP.hasFDerivAt.mul (hw (0,1)).hasFDerivAt).fderiv
  have h₂ : fderiv ℂ (pullHorizontal G Z W) p = _ :=
    ((hP.hasFDerivAt.mul (hw (1,0)).hasFDerivAt).add (hQ.hasFDerivAt.mul h.dZ.hasFDerivAt)).fderiv
  rw [h₁,h₂]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,smul_eq_mul,hz,hd,
    h.dcomp h.targetP, h.dcomp h.targetQ, zero_mul,mul_zero,zero_add,add_zero]
  constructor <;> ring

private theorem vertical_zero : pullVertical G Z W p = 0 := by
  have hz : G.P (fiberChart Z W p) = 0 := h.target_root
  rw [pullVertical,hz,zero_mul]

theorem target_simple : fderiv ℂ G.P (Z p.1,W p) (0,1) ≠ 0 := by
  intro ha
  apply h.simple
  rw [h.vertical.fderiv_eq, fderiv_mul h.unit.differentiableAt h.pullP_diff,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    h.vertical_zero,h.jet.2.1,ha]
  simp

private theorem punctured : ∀ᶠ a in 𝓝[≠] p.2, F.P (p.1,a) ≠ 0 := by
  have hs : HasDerivAt (fun v => F.P (p.1,v)) (fderiv ℂ F.P p (0,1)) p.2 :=
    h.sourceP.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hf : F.P (p.1,p.2) = 0 := h.contact
  filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hs).eventually_ne h.simple] with a ha
  exact fun he => ha (by rw [slope_def_field,he,hf,sub_zero,zero_div])

private theorem pullU_diff : DifferentiableAt ℝ (G.U ∘ fiberChart Z W) p :=
  h.targetU.comp (f := fiberChart Z W) p (h.chart_diff.restrictScalars ℝ)

private theorem adjusted_diff :
    DifferentiableAt ℝ (fun x => G.U (fiberChart Z W x) - Real.log ‖g x‖) p :=
  h.pullU_diff.sub (((h.unit.differentiableAt.restrictScalars ℝ).norm ℂ h.unit_ne).log
    (norm_ne_zero_iff.mpr h.unit_ne))

/-- Cancel the common factor of the two densities away from the contact.
Continuity gives the identity also at the root itself. -/
theorem log_density :
    (fun t => F.U (p.1,t)) =ᶠ[𝓝 p.2]
      (fun t => G.U (Z p.1,W (p.1,t)) - Real.log ‖g (p.1,t)‖) := by
  have hi : ContinuousAt (fun t => (p.1,t)) p.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hv := hi.tendsto.eventually h.vertical
  have he : (fun t => F.U (p.1,t)) =ᶠ[𝓝[≠] p.2]
      (fun t => G.U (Z p.1,W (p.1,t)) - Real.log ‖g (p.1,t)‖) := by
    filter_upwards [h.density,h.punctured,hv.filter_mono nhdsWithin_le_nhds] with t ht ht' ht''
    have hp : F.P (p.1,t) = g (p.1,t) * (G.P (Z p.1,W (p.1,t)) *
        fderiv ℂ W (p.1,t) (0,1)) := ht''
    rw [hp] at ht'
    have hg := left_ne_zero_of_mul ht'
    have hn : ‖G.P (Z p.1,W (p.1,t))‖ * ‖fderiv ℂ W (p.1,t) (0,1)‖ ≠ 0 := by
      rw [← norm_mul]
      exact norm_ne_zero_iff.mpr (right_ne_zero_of_mul ht')
    simp only [MetricFamily.ρ, MetricFamily.p,hp,norm_mul] at ht
    apply Real.exp_injective
    rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr hg),eq_div_iff (norm_ne_zero_iff.mpr hg)]
    apply mul_left_cancel₀ hn
    linear_combination ht
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE he
  have h₁ : ContinuousAt (fun t => F.U (p.1,t)) p.2 :=
    h.sourceU.continuousAt.comp (f := fun t => (p.1,t)) hi
  have h₂ : ContinuousAt (fun t => G.U (Z p.1,W (p.1,t)) - Real.log ‖g (p.1,t)‖) p.2 :=
    h.adjusted_diff.continuousAt.comp (f := fun t => (p.1,t)) hi
  exact tendsto_nhds_unique (h₁.continuousWithinAt.tendsto.congr' he) h₂.continuousWithinAt.tendsto

private theorem metric_pull :
    metricDerivative (G.U ∘ fiberChart Z W) p =
      fderiv ℂ W p (0,1) * metricDerivative G.U (Z p.1,W p) := by
  let L := fderiv ℝ G.U (Z p.1,W p)
  let a := fderiv ℂ W p (0,1)
  have he (v : ℂ) : (fderiv ℝ (G.U ∘ fiberChart Z W) p (0,v) : ℂ) = (L (0,v*a) : ℂ) := by
    rw [fderiv_comp p h.targetU (h.chart_diff.restrictScalars ℝ),
      (h.chart_diff.hasFDerivAt.restrictScalars ℝ).fderiv]
    change (L (fderiv ℂ (fiberChart Z W) p (0,v)) : ℂ) = _
    rw [h.dchart,zero_mul,show ((0,v) : ℂ × ℂ) = v • ((0,1) : ℂ × ℂ) by simp,
      map_smul,smul_eq_mul]
  have hl (v : ℂ) : (L (0,v) : ℂ) =
      v.re * (L (0,1) : ℂ) + v.im * (L (0,I) : ℂ) := by
    have hv : ((0,v) : ℂ × ℂ) = v.re • ((0,1) : ℂ × ℂ) + v.im • ((0,I) : ℂ × ℂ) := by
      simp [real_smul]
    rw [hv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ofReal_add,ofReal_mul,ofReal_mul]
  unfold metricDerivative
  rw [he,he,one_mul,hl a,hl (I*a),I_mul_re,I_mul_im,ofReal_neg]
  change _ = a * (((L (0,1) : ℂ) - I * (L (0,I) : ℂ)) / 2)
  conv_rhs => lhs; rw [← re_add_im a]
  ring_nf
  simp [I_sq]
  ring

omit h in
private theorem coeff_pull (Q S D H a b : ℂ) (ha : a ≠ 0) :
    coeff (Q*b) (S*b*a) (D*a^2) (a*H) = b * coeff Q S D H := by
  have he : coeff (Q*b) (S*b*a) (D*a^2) (a*H) = coeff (Q*b) (S*b) D H := by
    simpa only [inv_pow, div_inv_eq_mul,mul_comm H a] using
      coeff_fiber (Q*b) (S*b) D H a⁻¹ (inv_ne_zero ha)
  rw [he]
  unfold coeff
  ring

theorem pullback :
    frameCoeff (pullVertical G Z W) (pullHorizontal G Z W) (G.U ∘ fiberChart Z W) p =
      deriv Z p.1 * frameCoeff G.P G.Q G.U (Z p.1,W p) := by
  rw [frameCoeff,h.jet.1,h.jet.2.1,h.jet.2.2,h.metric_pull]
  exact coeff_pull _ _ _ _ _ _ h.fiber_ne

end ChartTransition

/-- Correction for the *source* frame, expressed using the source form.
The plus sign in the quadratic term accounts for changing S as well as Q
when rewriting (10) in the new frame. -/
def frameCorrection (F : MetricFamily) (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  let t := fderiv ℂ g p (0,1) / g p
  ((fderiv ℂ F.P p (1,0) - fderiv ℂ F.Q p (0,1)) * t +
    F.Q p * t^2 / 2) / fderiv ℂ F.P p (0,1)

/-- On a regular moving branch the added term is holomorphic in the
parameter. Thus it makes no contribution to the derivative in (8). -/
theorem frameCorrection_analytic {s : ℂ → ℂ} {z : ℂ}
    (hs : AnalyticAt ℂ s z) (hP : AnalyticAt ℂ F.P (z,s z))
    (hQ : AnalyticAt ℂ F.Q (z,s z)) (hg : AnalyticAt ℂ g (z,s z))
    (hn : g (z,s z) ≠ 0) (hp : fderiv ℂ F.P (z,s z) (0,1) ≠ 0) :
    AnalyticAt ℂ (fun t => frameCorrection F g (t,s t)) z := by
  have hd {A : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ A (z,s z)) (v : ℂ × ℂ) :
      AnalyticAt ℂ (fun x => fderiv ℂ A x v) (z,s z) :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv
  have ht := (hd hg (0,1)).div hg hn
  have hS := (hd hP (1,0)).sub (hd hQ (0,1))
  have he : AnalyticAt ℂ (frameCorrection F g) (z,s z) :=
    ((hS.mul ht).add ((hQ.mul (ht.pow 2)).div analyticAt_const two_ne_zero)).div (hd hP (0,1)) hp
  exact he.comp (f := fun t => (t,s t)) (analyticAt_id.prod hs)

namespace ChartTransition

variable (h : ChartTransition F G p Z W g)
include h

private theorem adjusted :
    frameCoeff F.P F.Q F.U p =
      frameCoeff (fun q => g q * pullVertical G Z W q) (fun q => g q * pullHorizontal G Z W q)
        (fun q => G.U (fiberChart Z W q) - Real.log ‖g q‖) p := by
  have hu : fiberU F.U p.1 p.2 =
      fiberU (fun q => G.U (fiberChart Z W q) - Real.log ‖g q‖) p.1 p.2 := by
    apply dz_congr
    exact h.log_density.mono fun _ he => congrArg Complex.ofReal he
  unfold frameCoeff
  rw [h.vertical.fderiv_eq,h.horizontal.fderiv_eq,h.horizontal.eq_of_nhds,
    metricDerivative_fiberU h.sourceU,hu,metricDerivative_fiberU h.adjusted_diff]

omit h in
private theorem correction_ring (g u P Q S : ℂ) (hn : g ≠ 0) :
    ((g * S - Q * u) * (u/g) + g * Q * (u/g)^2 / 2) / (g * P) =
      (S * (u/g) - Q * (u/g)^2 / 2) / P := by
  have he : (g * S - Q * u) * (u/g) + g * Q * (u/g)^2 / 2 =
      g * (S * (u/g) - Q * (u/g)^2 / 2) := by field_simp; ring
  rw [he,mul_div_mul_left _ _ hn]

private theorem correction :
    frameCorrection F g p =
      ((fderiv ℂ (pullVertical G Z W) p (1,0) - fderiv ℂ (pullHorizontal G Z W) p (0,1)) *
        (fderiv ℂ g p (0,1) / g p) - pullHorizontal G Z W p *
        (fderiv ℂ g p (0,1) / g p)^2 / 2) / fderiv ℂ (pullVertical G Z W) p (0,1) := by
  unfold frameCorrection
  rw [h.vertical.fderiv_eq,h.horizontal.fderiv_eq,h.horizontal.eq_of_nhds,
    fderiv_mul h.unit.differentiableAt h.pullP_diff,
    fderiv_mul h.unit.differentiableAt h.pullQ_diff]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    h.vertical_zero,zero_mul,add_zero,← sub_sub,← mul_sub]
  exact correction_ring _ _ _ _ _ h.unit_ne

/-- Combined coordinate change and arbitrary holomorphic frame change. -/
theorem frame_corrected :
    frameCoeff F.P F.Q F.U p =
      deriv Z p.1 * frameCoeff G.P G.Q G.U (Z p.1,W p) + frameCorrection F g p := by
  erw [h.adjusted, frameCoeff_unit h.pullP_diff h.pullQ_diff h.pullU_diff
    h.unit.differentiableAt h.unit_ne h.vertical_zero, coeff_frame _ _ _ _ _ _ h.unit_ne,
    ← h.pullback, h.correction]
  rfl

/-- For unchanged frames or frames differing by a function of the base,
the contact coefficient transforms as a one-form on the base. -/
theorem frame (hg : fderiv ℂ g p (0,1) = 0) :
    frameCoeff F.P F.Q F.U p =
      deriv Z p.1 * frameCoeff G.P G.Q G.U (Z p.1,W p) := by
  rw [h.frame_corrected]
  simp [frameCorrection,hg]

theorem moving_corrected {s t : ℂ → ℂ} (hs : s p.1 = p.2) (ht : t (Z p.1) = W p) :
    (F.root s).B p.1 = deriv Z p.1 * (G.root t).B (Z p.1) + frameCorrection F g p := by
  rw [moving_frame hs h.sourceP h.sourceQ h.sourceU, h.frame_corrected,
    moving_frame (p := (Z p.1,W p)) ht h.targetP h.targetQ h.targetU]

theorem moving (hg : fderiv ℂ g p (0,1) = 0) {s t : ℂ → ℂ}
    (hs : s p.1 = p.2) (ht : t (Z p.1) = W p) :
    (F.root s).B p.1 = deriv Z p.1 * (G.root t).B (Z p.1) := by
  rw [h.moving_corrected hs ht]
  simp [frameCorrection,hg]

end ChartTransition

/-- The affine frame used at the exceptional direction in `CenterData`. -/
def centerFamily {d : ℕ} (F : Levi.CP2.Form d) (H : ℂ × ℂ → ℝ) : MetricFamily :=
  ⟨pencilP F.A,pencilQ F.A,fun q => H q - Real.log ‖q.2⁻¹ ^ (d+2)‖⟩

/-- Inversion of the parameter gives exactly the contact summand used
in `CenterData.assemble`. -/
theorem ChartTransition.center {d : ℕ} {F : Levi.CP2.Form d} {H : ℂ × ℂ → ℝ}
    (h : ChartTransition (centerFamily F H) G p (fun t => t⁻¹) W g)
    (hg : fderiv ℂ g p (0,1) = 0) {s : ℂ → ℂ} (hs : s p.1⁻¹ = W p) :
    frameCoeff (pencilP F.A) (pencilQ F.A) (fun q => H q - Real.log ‖q.2⁻¹ ^ (d+2)‖) p =
      invertForm (G.root s).B p.1 := by
  have hn : p.1 ≠ 0 := by
    intro he
    have h' := h.base_ne
    rw [he] at h'
    exact h' (by simp)
  change frameCoeff (centerFamily F H).P (centerFamily F H).Q (centerFamily F H).U p = _
  rw [h.frame hg, invertForm, moving_frame (p := (p.1⁻¹, W p)) hs h.targetP h.targetQ h.targetU,
    (hasDerivAt_inv hn).deriv]
  ring

end Levi.ConePencil
