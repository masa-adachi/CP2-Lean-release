import Levi.PencilVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# Variation at fixed transverse coordinate

For dv = gω the density in the coordinate v is exp U / |g|.
We compute the derivative of its logarithm along a holomorphic graph
on which v is constant, recovering (4) in the original frame.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex
open scoped ComplexConjugate

variable {z w : ℂ} {f s : ℂ → ℂ}

theorem dz_log_norm (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    DifferentiableAt ℝ (fun t => (Real.log ‖f t‖ : ℂ)) z ∧
    dz (fun t => (Real.log ‖f t‖ : ℂ)) z = deriv f z / (2 * f z) := by
  let H := fun t => (Real.log ‖f t‖ : ℂ)
  have hd : DifferentiableAt ℝ H z := ofRealCLM.differentiableAt.comp z
    ((((hf.contDiffAt (n := 1)).restrict_scalars ℝ).norm ℂ hn).log
      (norm_ne_zero_iff.mpr hn) |>.differentiableAt le_rfl)
  have e : (fun t => exp (2 * H t)) =ᶠ[𝓝 z] fun t => f t * conj (f t) := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with t ht
    rw [mul_conj, ← Complex.sq_norm, ofReal_pow]
    simp only [H, two_mul, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.mpr ht), sq]
  have hc : DifferentiableAt ℝ (fun t => conj (f t)) z := (conjCLE.hasFDerivAt.comp z
    (hf.differentiableAt.restrictScalars ℝ).hasFDerivAt).differentiableAt
  have h := dz_congr e
  rw [dz_exp_two hd, e.eq_of_nhds, dz_mul (hf.differentiableAt.restrictScalars ℝ) hc,
    dz_conj (hf.differentiableAt.restrictScalars ℝ), dbar_hol hf.differentiableAt,
    dz_hol hf.differentiableAt, map_zero, mul_zero, zero_add] at h
  refine ⟨hd, (eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr ?_⟩
  apply mul_right_cancel₀ ((map_ne_zero (conj : ℂ →+* ℂ)).mpr hn)
  change dz H z * _ * _ = _
  linear_combination h

theorem dz_graph {W : ℂ × ℂ → ℂ}
    (hW : DifferentiableAt ℝ W (z, s z)) (hs : DifferentiableAt ℂ s z) :
    dz (fun t => W (t, s t)) z = dz (fun t => W (t, s z)) z +
      deriv s z * dz (fun w => W (z, w)) (s z) := by
  have hc : DifferentiableAt ℝ (fun x => conj (W x)) (z,s z) :=
    (conjCLE.hasFDerivAt.comp _ hW.hasFDerivAt).differentiableAt
  have h := dbar_graph hc hs
  have hg : DifferentiableAt ℝ (fun t => W (t,s t)) z :=
    hW.comp z (differentiableAt_id.prodMk (hs.restrictScalars ℝ))
  have ht : DifferentiableAt ℝ (fun t => W (t,s z)) z :=
    hW.comp z (differentiableAt_id.prodMk (differentiableAt_const _))
  have hw : DifferentiableAt ℝ (fun v => W (z,v)) (s z) :=
    hW.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [dbar_conj hg, dbar_conj ht, dbar_conj hw, ← map_mul, ← map_add] at h
  exact (starRingEnd ℂ).injective h

private theorem intrinsic_ring (p q g gz gw pz qw uz uw : ℂ)
    (hp : p ≠ 0) (hg : g ≠ 0) (hc : gz * p + g * pz = gw * q + g * qw) :
    uz + -(q / p) * uw - (gz / (2*g) + -(q / p) * (gw / (2*g))) =
      uz - q / p * uw + (pz - qw) / (2*p) := by
  have hx : gz / (2*g) + -(q / p) * (gw / (2*g)) = -((pz - qw) / (2*p)) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hp) hg)
    field_simp
    linear_combination (8 * p^2 * g^2) * hc
  rw [hx]
  ring

/-- Formula (4) along a leaf. The last two assumptions are respectively
closedness of gω and tangency of the graph. -/
theorem variation_intrinsic {P Q g : ℂ × ℂ → ℂ} {u : ℂ × ℂ → ℝ}
    (hu : DifferentiableAt ℝ u (z,s z)) (hg : AnalyticAt ℂ g (z,s z))
    (hs : DifferentiableAt ℂ s z) (hn : g (z,s z) ≠ 0) (hp : P (z,s z) ≠ 0)
    (hP : DifferentiableAt ℂ (fun t => P (t,s z)) z)
    (hQ : DifferentiableAt ℂ (fun a => Q (z,a)) (s z))
    (hc : deriv (fun t => g (t,s z) * P (t,s z)) z =
       deriv (fun a => g (z,a) * Q (z,a)) (s z))
    (hleaf : deriv s z = -(Q (z,s z) / P (z,s z))) :
    dz (fun t => (u (t,s t) : ℂ) - (Real.log ‖g (t,s t)‖ : ℂ)) z =
    variation (fun a => P (z,a)) (fun a => Q (z,a))
      (fun a => deriv (fun t => P (t,a)) z - deriv (fun b => Q (z,b)) a)
      (fiberU u z) (baseU u z) (s z) := by
  have hg0 : AnalyticAt ℂ (fun t => g (t,s z)) z :=
    hg.comp (f := fun t => (t,s z)) (analyticAt_id.prod analyticAt_const)
  have hg1 : AnalyticAt ℂ (fun a => g (z,a)) (s z) :=
    hg.comp (f := fun a => (z,a)) (analyticAt_const.prod analyticAt_id)
  have hG : DifferentiableAt ℝ (fun x => (Real.log ‖g x‖ : ℂ)) (z,s z) :=
    ofRealCLM.differentiableAt.comp _ ((((hg.contDiffAt (n := 1)).restrict_scalars ℝ).norm ℂ hn).log
      (norm_ne_zero_iff.mpr hn) |>.differentiableAt le_rfl)
  have hU : DifferentiableAt ℝ (fun x => (u x : ℂ)) (z,s z) :=
    ofRealCLM.differentiableAt.comp _ hu
  have hgr : DifferentiableAt ℝ (fun t => (t,s t)) z := differentiableAt_id.prodMk (hs.restrictScalars ℝ)
  have hu1 : DifferentiableAt ℝ (fun t => (u (t,s t) : ℂ)) z := hU.comp (g := fun x => (u x : ℂ)) z hgr
  have hg2 : DifferentiableAt ℝ (fun t => (Real.log ‖g (t,s t)‖ : ℂ)) z := hG.comp (g := fun x => (Real.log ‖g x‖ : ℂ)) z hgr
  rw [dz_sub hu1 hg2, dz_graph hU hs, dz_graph hG hs,
    (dz_log_norm hg0 hn).2,(dz_log_norm hg1 hn).2, hleaf]
  rw [deriv_mul hg0.differentiableAt hP,deriv_mul hg1.differentiableAt hQ] at hc
  unfold variation fiberU baseU
  exact intrinsic_ring _ _ _ _ _ _ _ _ _ hp hn hc

/-- Closedness follows from the first integral by symmetry of its Hessian. -/
theorem integral_closed {v P Q g : ℂ × ℂ → ℂ} (hv : ContDiffAt ℂ 2 v (z,w))
    (hP : ∀ᶠ t in 𝓝 z, g (t,w) * P (t,w) = fderiv ℂ v (t,w) (0,1))
    (hQ : ∀ᶠ a in 𝓝 w, g (z,a) * Q (z,a) = fderiv ℂ v (z,a) (1,0)) :
    deriv (fun t => g (t,w) * P (t,w)) z = deriv (fun a => g (z,a) * Q (z,a)) w := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hs := hv.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hz := (hasFDerivAt_id (𝕜 := ℂ) z).prodMk (hasFDerivAt_const w z)
  have hw := (hasFDerivAt_const (𝕜 := ℂ) z w).prodMk (hasFDerivAt_id w)
  have h₁ := (hd.hasFDerivAt.comp z hz).clm_apply (hasFDerivAt_const ((0:ℂ),(1:ℂ)) z)
  have h₂ := (hd.hasFDerivAt.comp w hw).clm_apply (hasFDerivAt_const ((1:ℂ),(0:ℂ)) w)
  rw [(h₁.congr_of_eventuallyEq hP).hasDerivAt.deriv,(h₂.congr_of_eventuallyEq hQ).hasDerivAt.deriv]
  simp [hs (1,0) (0,1)]

end Levi.ConePencil
