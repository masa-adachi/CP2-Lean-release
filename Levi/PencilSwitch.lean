import Levi.PencilDivisor
import Levi.PencilTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Switching the projective chart in the pencil

The source coordinates are [1 : t : w] on a finite part of the line
or [1 : t : 1/u] near the exceptional section. The target affine
coordinates are obtained by dividing all three entries by t.
We derive both pullback identities from homogeneity and the radial
identity. The only metric input is equality of regularized log densities
in the specified frames and their differentiability.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology

variable {d : ℕ} {F : Form d} {p : ℂ × ℂ} {U V H : ℂ × ℂ → ℝ}
  {W : ℂ × ℂ → ℂ} {ξ : ℂ → ℂ}

def finiteW (p : ℂ × ℂ) : ℂ := p.2 / p.1

def centerW (p : ℂ × ℂ) : ℂ := p.2⁻¹ / p.1

def switchUnit (d : ℕ) (p : ℂ × ℂ) : ℂ := p.1^(d+2)

theorem switchUnit_vertical (d : ℕ) (p : ℂ × ℂ) :
    fderiv ℂ (switchUnit d) p (0,1) = 0 := by
  have hd := (((hasDerivAt_id' p.1).pow (d+2)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℂ)))
  exact (DFunLike.congr_fun hd.fderiv (0,1)).trans (by simp)

/-- Agreement in regularized logarithmic coordinates on the fixed fiber.
The center chart uses `(centerFamily F H).U` as its source. -/
structure SwitchMetric (d : ℕ) (V U : ℂ × ℂ → ℝ) (p : ℂ × ℂ) (W : ℂ × ℂ → ℂ) : Prop where
  source : DifferentiableAt ℝ V p
  target : DifferentiableAt ℝ U (p.1⁻¹,W p)
  agree : ∀ᶠ v in 𝓝[≠] p.2,
    V (p.1,v) = U (p.1⁻¹,W (p.1,v)) - Real.log ‖p.1^(d+2)‖

/-- Compatibility of the original density is automatic from the vertical
pullback identity and the frame change. -/
private theorem switch_density {G : MetricFamily} (ht : p.1 ≠ 0)
    (hP : G.P =ᶠ[𝓝 p] fun x => switchUnit d x *
      pullVertical (affineFamily F U) (fun z => z⁻¹) W x)
    (hm : SwitchMetric d G.U U p W) :
    ∀ᶠ v in 𝓝[≠] p.2, G.ρ p.1 v =
      (affineFamily F U).ρ p.1⁻¹ (W (p.1,v)) * ‖fderiv ℂ W (p.1,v) (0,1)‖ := by
  have hv : ContinuousAt (fun v => (p.1,v)) p.2 := continuousAt_const.prodMk continuousAt_id
  have hn : 0 < ‖p.1^(d+2)‖ := norm_pos_iff.mpr (pow_ne_zero _ ht)
  filter_upwards [hm.agree,(hv.tendsto.eventually hP).filter_mono nhdsWithin_le_nhds]
    with v hu hp
  simp only [MetricFamily.ρ,MetricFamily.p,hp,hu,switchUnit,pullVertical,fiberChart,
    affineFamily,norm_mul,Real.exp_sub,Real.exp_log hn]
  field_simp
  ring

/-- A common notation for either choice of source fiber variable. -/
private def switchW (ξ : ℂ → ℂ) (x : ℂ × ℂ) := ξ x.2 / x.1

private theorem switchW_analytic (ht : p.1 ≠ 0) (hξ : AnalyticAt ℂ ξ p.2) :
    AnalyticAt ℂ (switchW ξ) p :=
  (hξ.comp (f := Prod.snd) analyticAt_snd).div analyticAt_fst ht

private theorem switchW_diff (ht : p.1 ≠ 0) (hξ : AnalyticAt ℂ ξ p.2) :
    fderiv ℂ (switchW ξ) p (0,1) = deriv ξ p.2 / p.1 ∧
    fderiv ℂ (switchW ξ) p (1,0) = ξ p.2 * (-(p.1 ^ 2)⁻¹) := by
  have hv := hξ.differentiableAt.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℂ))
  have hb := (hasDerivAt_inv ht).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℂ))
  unfold switchW
  simp only [div_eq_mul_inv]
  have hd := (hv.mul hb).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  simp [mul_comm]

private theorem switch_hom (F : Form d) (t y : ℂ) (ht : t ≠ 0) (j : Fin 3) :
    F.A ![1,t,y] j = t^(d+1) * F.A ![t⁻¹,1,y/t] j := by
  have he : ![1,t,y] = t • (![t⁻¹,1,y/t] : Vec) := by
    funext i
    match i with
    | 0 => exact (mul_inv_cancel₀ ht).symm
    | 1 => exact (mul_one t).symm
    | 2 => exact (mul_div_cancel₀ _ ht).symm
  rw [he,F.hom]

private theorem switch_radial (F : Form d) (t y : ℂ) (ht : t ≠ 0) :
    F.A ![t⁻¹,1,y/t] 1 = t * (F.A ![t⁻¹,1,y/t] 2 * (y * (-(t^2)⁻¹)) +
      F.A ![t⁻¹,1,y/t] 0 * (-(t^2)⁻¹)) := by
  let x : Vec := ![t⁻¹,1,y/t]
  have h : F.A x 0 * t⁻¹ + F.A x 1 * 1 + F.A x 2 * (y/t) = 0 := by
    simpa only [Fin.sum_univ_three] using F.radial x
  rw [mul_one,add_comm (_ * _) (F.A x 1),add_assoc] at h
  change F.A x 1 = t * (F.A x 2 * (y * (-(t^2)⁻¹)) + F.A x 0 * (-(t^2)⁻¹))
  rw [eq_neg_of_add_eq_zero_left h]
  field_simp
  ring

/-- The angular coefficient follows from the radial identity. Homogeneity
alone determines only the vertical coefficient. -/
private theorem switch_coeff (F : Form d) (U : ℂ × ℂ → ℝ) (ht : p.1 ≠ 0)
    (hξ : AnalyticAt ℂ ξ p.2) :
    F.A ![1,p.1,ξ p.2] 2 * deriv ξ p.2 =
        switchUnit d p * pullVertical (affineFamily F U) (fun z => z⁻¹) (switchW ξ) p ∧
    F.A ![1,p.1,ξ p.2] 1 =
        switchUnit d p * pullHorizontal (affineFamily F U) (fun z => z⁻¹) (switchW ξ) p := by
  constructor
  · rw [pullVertical,(switchW_diff ht hξ).1,switch_hom F _ _ ht, switchUnit, pow_succ _ (d+1)]
    change _ = _ * (F.A ![p.1⁻¹,1,ξ p.2/p.1] 2 * _)
    rw [mul_assoc (_ ^ _) p.1, mul_left_comm p.1,
      mul_div_cancel₀ _ ht,mul_assoc]
  · rw [pullHorizontal,(switchW_diff ht hξ).2,(hasDerivAt_inv ht).deriv,
      switch_hom F _ _ ht, switch_radial F _ _ ht, switchUnit,pow_succ _ (d+1),mul_assoc]
    rfl

private theorem switch_chart {G : MetricFamily}
    (ht : p.1 ≠ 0) (hξ : AnalyticAt ℂ ξ p.2) (hd : deriv ξ p.2 ≠ 0)
    (h₀ : G.P p = 0) (hs : fderiv ℂ G.P p (0,1) ≠ 0)
    (hm : SwitchMetric d G.U U p (switchW ξ))
    (hp : ∀ᶠ x in 𝓝 p, G.P x = F.A ![1,x.1,ξ x.2] 2 * deriv ξ x.2 ∧
        G.Q x = F.A ![1,x.1,ξ x.2] 1) :
    ChartTransition G (affineFamily F U) p (fun t => t⁻¹) (switchW ξ) (switchUnit d) := by
  have he : ∀ᶠ x in 𝓝 p,
      G.P x = switchUnit d x * pullVertical (affineFamily F U) (fun t => t⁻¹) (switchW ξ) x ∧
      G.Q x = switchUnit d x * pullHorizontal (affineFamily F U) (fun t => t⁻¹) (switchW ξ) x := by
    filter_upwards [hp,continuousAt_fst.eventually_ne ht,
      continuousAt_snd.eventually hξ.eventually_analyticAt] with x hx hx₀ hxξ
    obtain ⟨h₁,h₂⟩ := switch_coeff F U hx₀ hxξ
    exact ⟨hx.1.trans h₁,hx.2.trans h₂⟩
  have hv : G.P =ᶠ[𝓝 p] fun x => switchUnit d x *
      pullVertical (affineFamily F U) (fun t => t⁻¹) (switchW ξ) x := he.mono fun _ h => h.1
  exact {
    base := analyticAt_id.inv ht
    fiber := switchW_analytic ht hξ
    unit := analyticAt_fst.pow _
    base_ne := by rw [(hasDerivAt_inv ht).deriv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ ht))
    fiber_ne := by rw [(switchW_diff ht hξ).1]; exact div_ne_zero hd ht
    unit_ne := pow_ne_zero _ ht
    targetP := affine_diff F _ 2
    targetQ := affine_diff F _ 0
    sourceU := hm.source
    targetU := hm.target
    vertical := hv
    horizontal := he.mono fun _ h => h.2
    contact := h₀
    simple := hs
    density := switch_density ht hv hm }

/-- Transition from the finite part of the pencil's second chart. -/
theorem finite_switch (ht : p.1 ≠ 0) (h₀ : (finiteFamily F V).P p = 0)
    (hs : fderiv ℂ (finiteFamily F V).P p (0,1) ≠ 0)
    (hm : SwitchMetric d V U p finiteW) :
    ChartTransition (finiteFamily F V) (affineFamily F U) p (fun t => t⁻¹) finiteW (switchUnit d) := by
  refine switch_chart (ξ := id) ht analyticAt_id (by simp) h₀ hs hm ?_
  exact Eventually.of_forall fun x => by simp [finiteFamily]

/-- Transition from the chart at the exceptional section. The extra
derivative of 1/u is the factor appearing in `pencilP`. -/
theorem center_switch (ht : p.1 ≠ 0) (hu : p.2 ≠ 0)
    (h₀ : pencilP F.A p = 0) (hs : fderiv ℂ (pencilP F.A) p (0,1) ≠ 0)
    (hm : SwitchMetric d (centerFamily F H).U U p centerW) :
    ChartTransition (centerFamily F H) (affineFamily F U) p (fun t => t⁻¹) centerW (switchUnit d) := by
  refine switch_chart (ξ := fun v => v⁻¹) ht (analyticAt_id.inv hu) ?_ h₀ hs hm ?_
  · rw [(hasDerivAt_inv hu).deriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hu))
  filter_upwards [continuousAt_snd.eventually_ne hu] with x hx
  refine ⟨?_,rfl⟩
  rw [(hasDerivAt_inv hx).deriv]
  change -F.A ![1,x.1,x.2⁻¹] 2 / x.2^2 = _
  rw [div_eq_mul_inv,neg_mul,mul_neg]

end Levi.ConePencil
