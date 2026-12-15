import Levi.JNear

/-!
# Convergence of the local Jouanolou field and its derivative

The map from the coefficients to the tangent vector of the affine
chart is linear. Uniform first-order control on the closed ball therefore
gives convergence of both evaluations at varying interior points.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Filter Topology

private def rotate : Vec →L[ℂ] Vec where
  toFun v := ![v 1, -v 0, 0]
  map_add' u v := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

variable {d : ℕ}

theorem field_diff (F : Form d) : Differentiable ℂ (field F) :=
  rotate.differentiable.comp F.diff

private theorem field_deriv (F : Form d) (v : Vec) :
    fderiv ℂ (field F) v = rotate.comp (fderiv ℂ F.A v) :=
  (rotate.hasFDerivAt.comp v (F.diff v).hasFDerivAt).fderiv

private theorem near_eval {Y : Type*} [NormedAddCommGroup Y]
    {u : ℕ → Vec → Y} {f : Vec → Y} {x : Vec} (hc : ContinuousAt f x)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ n w, ‖w‖ ≤ 2 → ‖u n w - f w‖ ≤ e n)
    (hx : ‖x‖ < 2) {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => u n (v n)) atTop (𝓝 (f x)) := by
  have h : Tendsto (fun n => u n (v n) - f (v n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hv.norm.eventually_lt_const hx] with n hnv
    exact hn n _ hnv.le
  have h' := h.add (hc.tendsto.comp hv)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h'

variable {F : ℕ → Form d} {e : ℕ → ℝ}

theorem near_A (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    {x : Vec} (hx : ‖x‖ < 2) {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => (F n).A (v n)) atTop (𝓝 ((form d).A x)) :=
  near_eval (u := fun n => (F n).A) (form d).diff.continuous.continuousAt he
    (fun n w hw => (hn n w hw).1) hx hv

theorem near_field (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    {x : Vec} (hx : ‖x‖ < 2) {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => field (F n) (v n)) atTop (𝓝 (field (form d) x)) :=
  rotate.continuous.continuousAt.tendsto.comp (near_A he hn hx hv)

theorem near_df (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    {x : Vec} (hx : ‖x‖ < 2) {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => fderiv ℂ (field (F n)) (v n)) atTop
      (𝓝 (fderiv ℂ (field (form d)) x)) := by
  have ha : AnalyticAt ℂ (form d).A x :=
    AnalyticAt.pi (f := fun i y => (form d).A y i) (fun i => (form d).analytic i x)
  have ht := near_eval (u := fun n => fderiv ℂ (F n).A) ha.fderiv.continuousAt he
    (fun n w hw => (hn n w hw).2) hx hv
  simp only [field_deriv]
  exact (ContinuousLinearMap.compL ℂ Vec Vec Vec rotate).continuous.continuousAt.tendsto.comp ht

end Levi.CP2.Jouanolou
