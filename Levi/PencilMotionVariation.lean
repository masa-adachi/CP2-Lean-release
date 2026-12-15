import Levi.PencilMotionDensity

/-!
# First variation in the transported collar

Differentiating the horizontal equation in the initial point and
interchanging the two complex derivatives computes the derivative of
the metric factor. The two terms involving the fiber derivative of P
cancel, leaving the curl of the original form.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set Metric
open scoped ContDiff

theorem dz_add {z : ℂ} {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun t => f t + g t) z = dz f z + dz g z := by
  simp only [dz,fderiv_add hf hg,ContinuousLinearMap.add_apply]
  ring

namespace CollarMotion
variable {z w : ℂ} {B : Set ℂ} {G : MetricFamily} {V : Set (ℂ × ℂ)}
  (A : CollarMotion G V z B)

def factor (p : ℂ × ℂ) := G.P (p.1,A.T p) * fderiv ℂ A.T p (0,1)

def correction (p : ℂ × ℂ) := Real.log ‖G.P (p.1,A.T p) * fderiv ℂ A.T p (0,1)‖

theorem factor_initial (hw : w ∈ A.W) : A.factor (z,w) = G.P (z,w) := by
  rw [factor,A.initial w hw,A.initial_vertical hw,mul_one]

theorem factor_ne (hw : w ∈ A.W) : A.factor (z,w) ≠ 0 :=
  mul_ne_zero (A.regular z (mem_ball_self A.pos) w hw) (A.vertical z (mem_ball_self A.pos) w hw)

theorem factor_hol (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w)) :
    AnalyticAt ℂ A.factor (z,w) := by
  have ht := A.hol z (mem_ball_self A.pos) w hw
  have he : AnalyticAt ℂ G.P (z,A.T (z,w)) := by rw [A.initial w hw]; exact hp
  exact (he.comp (f := fun p => (p.1,A.T p)) (analyticAt_fst.prod ht)).mul
    (ContactDivision.analyticW ht)

theorem correction_smooth (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w)) :
    ContDiffAt ℝ ∞ A.correction (z,w) :=
  (((A.factor_hol hw hp).contDiffAt.restrict_scalars ℝ).norm ℂ (A.factor_ne hw)).log
    (norm_ne_zero_iff.mpr (A.factor_ne hw))

theorem horizontal_deriv (hw : w ∈ A.W) :
    deriv (fun t => A.T (t,w)) z = fderiv ℂ A.T (z,w) (1,0) :=
  ((A.hol z (mem_ball_self A.pos) w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z w))).deriv

private theorem horizontal_eq (hw : w ∈ A.W) :
    G.P (z,w) * fderiv ℂ A.T (z,w) (1,0) = -G.Q (z,w) := by
  have ht := A.ode z (mem_ball_self A.pos) w hw
  have hn := A.regular z (mem_ball_self A.pos) w hw
  rw [A.initial w hw] at ht hn
  rw [ht,mul_neg,mul_div_cancel₀ _ hn]

private theorem horizontal_diff (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w))
    (hq : AnalyticAt ℂ G.Q (z,w)) :
    deriv (fun v => G.P (z,v)) w * fderiv ℂ A.T (z,w) (1,0) +
      G.P (z,w) * deriv (fun t => fderiv ℂ A.T (t,w) (0,1)) z =
      -deriv (fun v => G.Q (z,v)) w := by
  let H (p : ℂ × ℂ) := fderiv ℂ A.T p (1,0)
  have ht := A.hol z (mem_ball_self A.pos) w hw
  have hH : AnalyticAt ℂ H (z,w) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp ht.fderiv
  have hm := integral_closed (z := z) (w := w) (g := fun _ => 1)
    (P := contactW A.T) (Q := H) ht.contDiffAt
    (Eventually.of_forall fun _ => one_mul _) (Eventually.of_forall fun _ => one_mul _)
  simp only [one_mul,contactW] at hm
  have hv : AnalyticAt ℂ (fun v => (z,v)) w := analyticAt_const.prod analyticAt_id
  have he : (fun v => G.P (z,v) * H (z,v)) =ᶠ[𝓝 w] fun v => -G.Q (z,v) :=
    (A.opened.eventually_mem hw).mono fun v hv => A.horizontal_eq hv
  rw [hm]
  exact (deriv_mul (c := fun v => G.P (z,v)) (d := fun v => H (z,v))
    (hp.comp hv).differentiableAt (hH.comp hv).differentiableAt).symm.trans
      (he.deriv_eq.trans (hq.comp hv).differentiableAt.hasDerivAt.neg.deriv)

private theorem alongP (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w)) :
    deriv (fun t => G.P (t,A.T (t,w))) z = deriv (fun t => G.P (t,w)) z +
      deriv (fun v => G.P (z,v)) w * fderiv ℂ A.T (z,w) (1,0) := by
  have he : AnalyticAt ℂ G.P (z,A.T (z,w)) := by rw [A.initial w hw]; exact hp
  have hT := (A.hol z (mem_ball_self A.pos) w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z w))
  have ha := (he.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk hT)).deriv
  have hb := (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z w))).deriv
  have hc := (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w z).prodMk (hasDerivAt_id' w))).deriv
  simp only [Function.comp_def,A.initial w hw] at ha hb hc
  rw [ha,hb,hc]
  have h (q : ℂ) : ((1,q) : ℂ × ℂ) = (1,0) + q • ((0,1) : ℂ × ℂ) := by simp
  rw [h,map_add,map_smul,smul_eq_mul,mul_comm]

theorem factor_deriv (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w))
    (hq : AnalyticAt ℂ G.Q (z,w)) :
    deriv (fun t => A.factor (t,w)) z = G.curl z w := by
  have ht := A.hol z (mem_ball_self A.pos) w hw
  have hg : AnalyticAt ℂ (fun t => (t,w)) z := analyticAt_id.prod analyticAt_const
  have he : AnalyticAt ℂ G.P (z,A.T (z,w)) := by rw [A.initial w hw]; exact hp
  have ha : AnalyticAt ℂ (fun t => G.P (t,A.T (t,w))) z :=
    he.comp (f := fun t => (t,A.T (t,w))) (analyticAt_id.prod (ht.comp (f := fun t => (t,w)) hg))
  have hb : AnalyticAt ℂ (fun t => fderiv ℂ A.T (t,w) (0,1)) z :=
    (ContactDivision.analyticW ht).comp (f := fun t => (t,w)) hg
  change deriv (fun t => G.P (t,A.T (t,w)) * fderiv ℂ A.T (t,w) (0,1)) z =
    deriv (fun t => G.P (t,w)) z - deriv (fun v => G.Q (z,v)) w
  rw [deriv_mul ha.differentiableAt hb.differentiableAt,A.alongP hw hp,
    A.initial_vertical hw,mul_one,A.initial w hw,add_assoc,A.horizontal_diff hw hp hq,
    sub_eq_add_neg]


/-- The derivative along a leaf of the transported log density is the
intrinsic first variation of the regularized metric. -/
theorem variation (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w))
    (hq : AnalyticAt ℂ G.Q (z,w)) (hu : ContDiffAt ℝ 1 G.U (z,w)) :
    dz (fun t => (A.logDensity t w : ℂ)) z = G.r z w := by
  let s (t : ℂ) := A.T (t,w)
  let f (t : ℂ) := A.factor (t,w)
  have he : s z = w := A.initial w hw
  have hs : DifferentiableAt ℂ s z :=
    ((A.hol z (mem_ball_self A.pos) w hw).comp (f := fun t => (t,w))
      (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hU : DifferentiableAt ℝ (fun p => (G.U p : ℂ)) (z,s z) := by
    rw [he]
    exact Complex.ofRealCLM.differentiableAt.comp _ (hu.differentiableAt le_rfl)
  have hg : DifferentiableAt ℝ (fun t => (G.U (t,s t) : ℂ)) z :=
    hU.comp (g := fun p => (G.U p : ℂ)) z (differentiableAt_id.prodMk (hs.restrictScalars ℝ))
  have hf : AnalyticAt ℂ f z := (A.factor_hol hw hp).comp (f := fun t => (t,w))
    (analyticAt_id.prod analyticAt_const)
  obtain ⟨hL,hL'⟩ := dz_log_norm hf (A.factor_ne hw)
  have hd : deriv s z = -(G.Q (z,w) / G.P (z,w)) := by
    rw [show deriv s z = _ from A.horizontal_deriv hw,A.ode z (mem_ball_self A.pos) w hw,
      A.initial w hw]
  have h₀ : f z = G.P (z,w) := A.factor_initial hw
  have h₁ : deriv f z = G.curl z w := A.factor_deriv hw hp hq
  have h₂ : (fun t => (A.logDensity t w : ℂ)) =
      fun t => (G.U (t,s t) : ℂ) + (Real.log ‖f t‖ : ℂ) := funext fun _ => Complex.ofReal_add _ _
  rw [h₂,dz_add hg hL,hL',dz_graph hU hs,h₁,h₀,hd,he,neg_mul,← sub_eq_add_neg]
  rfl

end CollarMotion
end Levi.ConePencil
