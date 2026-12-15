import Levi.ConeCofactor
import Levi.ConeJets

/-!
# The complex Hessian in a holomorphic projective coordinate system

The two real accelerations of a holomorphic curve have opposite signs.
Thus the planar Laplacian of a composite uses just the velocity of the
curve, even when that velocity is zero. This gives the local symbol of
the projective operator with no first-order term.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff

private theorem curve_velocity {g : ℂ → Pair} {z : ℂ} (hg : AnalyticAt ℂ g z) (u : ℂ) :
    fderiv ℝ g z u = u • deriv g z :=
  DFunLike.congr_fun (hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv u

private theorem curve_acceleration {g : ℂ → Pair} (hg : AnalyticAt ℂ g 0) (u : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ g z u) 0 u = u • u • deriv (deriv g) 0 := by
  have he : (fun z => fderiv ℝ g z u) =ᶠ[𝓝 0] fun z => u • deriv g z :=
    hg.eventually_analyticAt.mono fun _ hz => curve_velocity hz u
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun
    ((hg.deriv.differentiableAt.hasDerivAt.const_smul u).hasFDerivAt.restrictScalars ℝ).fderiv u

theorem lap_curve {q : Pair → ℝ} {g : ℂ → Pair}
    (hg : AnalyticAt ℂ g 0) (hq : ContDiffAt ℝ ∞ q (g 0)) :
    planarLap (q ∘ g) 0 = HessC q (g 0) (deriv g 0) := by
  have hc : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt.restrict_scalars ℝ
  rw [planarLap,pullSecond_eq hc hq,pullSecond_eq hc hq]
  simp only [pullSecond,scalarJet,iteratedFDeriv_one_apply,iteratedFDeriv_two_apply,
    curve_velocity hg,curve_acceleration hg,one_smul,← mul_smul,Complex.I_mul_I,
    neg_smul,map_neg,HessC,Hess]
  ring

theorem hessC_smul (q : Pair → ℝ) (x v : Pair) (a : ℂ) :
    HessC q x (a • v) = ‖a‖ ^ 2 * HessC q x v := by
  have expand (b : ℂ) : b • v = b.re • v + b.im • (Complex.I • v) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • v) (Complex.re_add_im b).symm
  rw [HessC,← mul_smul,expand a,expand (Complex.I*a),Complex.I_mul_re,Complex.I_mul_im,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [HessC,Hess,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem symbol_line_deriv {v : Vec} {e : PartialHomeomorph P Pair}
    (ha : AnalyticAt ℂ (e ∘ point) v) (j : Fin 3) :
    deriv (line e v j) 0 = fderiv ℂ (e ∘ point) v (unitVec j) := by
  have h : DifferentiableAt ℂ (e ∘ point) (axis v j 0) := by
    rw [axis_zero]
    exact ha.differentiableAt
  simpa only [axis_zero] using (h.hasFDerivAt.comp_hasDerivAt 0 (axis_deriv v j 0)).deriv

theorem lap_symbol {f : P → ℝ} {v : Vec} {e : PartialHomeomorph P Pair}
    (hv : v ≠ 0) (hi : point v ∈ e.source) (ha : AnalyticAt ℂ (e ∘ point) v)
    (hf : ContDiffAt ℝ ∞ (f ∘ e.symm) (e (point v))) :
    lapAt f v = weight v * ∑ j : Fin 3, HessC (f ∘ e.symm) (e (point v))
      (fderiv ℂ (e ∘ point) v (unitVec j)) := by
  unfold lapAt
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h0 : Tendsto (axis v j) (𝓝 0) (𝓝 v) := by
    simpa only [axis_zero] using (axis_analytic v j 0).continuousAt.tendsto
  have he : line f v j =ᶠ[𝓝 0] (f ∘ e.symm) ∘ line e v j := by
    filter_upwards [((continuousAt_point hv).tendsto.comp h0).eventually
      (e.open_source.eventually_mem hi)] with z hz
    exact congrArg f (e.left_inv hz).symm
  have hg : AnalyticAt ℂ (line e v j) 0 := by
    have hc : AnalyticAt ℂ (e ∘ point) (axis v j 0) := by rwa [axis_zero]
    exact hc.comp (axis_analytic v j 0)
  have hq : ContDiffAt ℝ ∞ (f ∘ e.symm) (line e v j 0) := by rwa [line_zero]
  rw [planarLap_congr he,lap_curve hg hq,line_zero,symbol_line_deriv ha]

end Levi.CP2.ConeMetric
