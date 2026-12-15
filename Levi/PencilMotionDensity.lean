import Levi.PencilMotionGlue
import Levi.PencilSideBounds

/-!
# Constant curvature and common boundary trace in the transported coordinate

Along each regular fiber the Jacobian of the leaf motion and the
coefficient of the form restore the metric density. The logarithm of
each factor is harmonic. Pulling back a straightening of the target
fiber gives the same half-plane profile on the reference fiber.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.Transverse Filter Topology Set Metric
open scoped ContDiff

variable {z t a w : ℂ} {B : Set ℂ}

namespace CollarMotion
variable {G : MetricFamily} {V : Set (ℂ × ℂ)} (A : CollarMotion G V z B)

def logDensity (t w : ℂ) : ℝ :=
  G.U (t,A.T (t,w)) + Real.log ‖G.P (t,A.T (t,w)) * fderiv ℂ A.T (t,w) (0,1)‖

theorem fiber_hol (ht : t ∈ ball z A.r) (hw : w ∈ A.W) :
    AnalyticAt ℂ (fun v => A.T (t,v)) w :=
  (A.hol t ht w hw).comp (f := fun v => (t,v)) (analyticAt_const.prod analyticAt_id)

theorem fiber_deriv (ht : t ∈ ball z A.r) (hw : w ∈ A.W) :
    deriv (fun v => A.T (t,v)) w = fderiv ℂ A.T (t,w) (0,1) :=
  ((A.hol t ht w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w t).prodMk (hasDerivAt_id' w))).deriv

theorem initial_vertical (hw : w ∈ A.W) : fderiv ℂ A.T (z,w) (0,1) = 1 := by
  have he : (fun v => A.T (z,v)) =ᶠ[𝓝 w] id :=
    (A.opened.eventually_mem hw).mono (fun v hv => A.initial v hv)
  rw [← A.fiber_deriv (mem_ball_self A.pos) hw,he.deriv_eq,deriv_id]

theorem initial_density (hw : w ∈ A.W) :
    A.logDensity z w = G.U (z,w) + Real.log ‖G.P (z,w)‖ := by
  rw [logDensity,A.initial w hw,A.initial_vertical hw,mul_one]

end CollarMotion

namespace SolvedPencil
variable {d : ℕ} {F : Form d} {M : Set P} (S : SolvedPencil F M)
    (A : CollarMotion (omittedFamily F a (S.localU a)) (omittedReal M a) z B)

/-- The curvature equation in the fixed collar coordinate. -/
theorem motion_curvature (hM : IsClosed M) (ht : t ∈ ball z A.r)
    (ho : t ∉ badParameters F M) (hw : w ∈ A.W) (hm : omittedPoint z a w ∉ M) :
    ContDiffAt ℝ ∞ (A.logDensity t) w ∧
      planarLap (A.logDensity t) w = 4 * Real.exp (2 * A.logDensity t w) := by
  let g (v : ℂ) := A.T (t,v)
  let H (v : ℂ) := S.localU a (t,v)
  let J (v : ℂ) := omittedP F t a (g v) * fderiv ℂ A.T (t,v) (0,1)
  have hg : AnalyticAt ℂ g w := A.fiber_hol ht hw
  have hJ : AnalyticAt ℂ J w := ((omittedP_hol _ _ _ _).comp hg).mul
    ((ContactDivision.analyticW (A.hol t ht w hw)).comp (f := fun v => (t,v))
      (analyticAt_const.prod analyticAt_id))
  have hn : J w ≠ 0 := mul_ne_zero (A.regular t ht w hw) (A.vertical t ht w hw)
  have hL : ContDiffAt ℝ ∞ (fun v => Real.log ‖J v‖) w :=
    ((hJ.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hu : omittedPoint t a (g w) ∉ M := fun h => hm ((A.boundary t ht w hw).mp h)
  have hH : ContDiffAt ℝ ∞ H (g w) := S.local_smooth a ho hu
  have hs : ContDiffAt ℝ ∞ (A.logDensity t) w :=
    (hH.comp w (hg.contDiffAt.restrict_scalars ℝ)).add hL
  refine ⟨hs,?_⟩
  have he : H ∘ g = fun v => A.logDensity t v - Real.log ‖J v‖ :=
    funext fun v => (add_sub_cancel_right _ _).symm
  have hl : planarLap (H ∘ g) w = planarLap (A.logDensity t) w := by
    rw [he,planarLap_sub hs hL,planarLap_log_norm hJ hn,sub_zero]
  have hc : planarLap H (g w) =
      4 * ‖omittedP F t a (g w)‖^2 * Real.exp (2 * H (g w)) :=
    S.local_equation a ho hu hM hH
  have hd : deriv g w = fderiv ℂ A.T (t,w) (0,1) := A.fiber_deriv ht hw
  change _ = 4 * Real.exp (2 * (H (g w) + Real.log ‖J w‖))
  rw [← hl,ConeMetric.lap_comp (hH.of_le (WithTop.coe_le_coe.mpr le_top)) hg,hc,
    hd,mul_add,Real.exp_add,two_mul (Real.log _),Real.exp_add,Real.exp_log
      (norm_pos_iff.mpr hn)]
  unfold J
  rw [norm_mul]
  ring


private theorem affine_chart (ht : t ∉ badParameters F M)
    (h : (𝓝[{v | affinePoint (t,v) ∉ M}] w).NeBot)
    (hm : affinePoint (t,w) ∈ M) :
    ∃ i, w ≠ (S t ht).domains.a i := by
  by_contra! hh
  let D := (S t ht).domains
  have hv : Tendsto (fun v => v - w) (𝓝[≠] w) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id : Tendsto (fun v : ℂ => v) (𝓝 w) (𝓝 w)).sub_const w).mono_left
        (nhdsWithin_le_nhds (s := {w}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact sub_ne_zero.mpr hv
  have hb (i : Bool) : ∀ᶠ v in 𝓝[≠] w, (v - D.a i)⁻¹ ∉ D.D i := by
    rw [show D.a i = w from (hh i).symm]
    exact (tendsto_inv₀_nhdsWithin_ne_zero.comp hv) (Bornology.isBounded_def.mp (D.bounded i))
  have hs : {v | affinePoint (t,v) ∉ M} ⊆ {w}ᶜ := by
    intro v hv he
    exact hv ((show v = w from he).symm ▸ hm)
  obtain ⟨v,hv,hb'⟩ := ((show ∀ᶠ v in 𝓝[{y | affinePoint (t,y) ∉ M}] w, affinePoint (t,v) ∉ M from self_mem_nhdsWithin).and
    ((eventually_all.mpr hb).filter_mono (nhdsWithin_mono w hs))).exists
  obtain ⟨i,_,hi⟩ := D.covers v hv
  exact hb' i hi

include S in
/-- At an approached boundary point one of the two chart straightenings
is defined. This avoids a further choice of projective plaques. -/
theorem local_straight (hc : point ![0,0,1] ∉ M) (ht : t ∉ badParameters F M)
    (h : (𝓝[{v | omittedPoint t a v ∉ M}] w).NeBot) (hm : omittedPoint t a w ∈ M) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f w ∧ deriv f w ≠ 0 ∧
      ∀ᶠ v in 𝓝 w, omittedPoint t a v ∈ M ↔ (f v).im = 0 := by
  have hw : w ≠ 0 := fun he => hc (by simpa [omittedPoint,omittedLift,he] using hm)
  let j (v : ℂ) := v⁻¹+a
  have hj : AnalyticAt ℂ j w := (analyticAt_id.inv hw).add analyticAt_const
  have hj' : deriv j w ≠ 0 := by
    rw [(((hasDerivAt_id' w).inv hw).add_const a).deriv]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hw)
  have ht' : Tendsto j (𝓝[{v | omittedPoint t a v ∉ M}] w)
      (𝓝[{v | affinePoint (t,v) ∉ M}] (j w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_id.eventually_ne hw).filter_mono nhdsWithin_le_nhds] with v hv hv'
    change omittedPoint t a v ∉ M at hv
    rw [omittedPoint_inverse t a (show v ≠ 0 from hv')] at hv
    exact hv
  rw [omittedPoint_inverse t a hw] at hm
  obtain ⟨i,hi⟩ := S.affine_chart ht ht'.neBot hm
  let b := (S t ht).domains.a i
  have hx : flipCoord b (j w) ∈ frontier ((S t ht).domains.D i) := by
    rw [(S t ht).domains.exactBoundary,mem_preimage,flipCoord,omittedPoint_eq t hi]
    exact hm
  obtain ⟨f,hf,hd,he⟩ := (S t ht).straight i _ hx
  let g := flipCoord b ∘ j
  have hg : AnalyticAt ℂ g w := (flipCoord_hol hi).comp hj
  have hg' : deriv g w ≠ 0 := by
    rw [deriv_comp w (flipCoord_hol hi).differentiableAt hj.differentiableAt]
    exact mul_ne_zero (flipCoord_ne hi) hj'
  refine ⟨f ∘ g,hf.comp (f := g) hg,?_,?_⟩
  · rw [deriv_comp (h := g) w hf.differentiableAt hg.differentiableAt]
    exact mul_ne_zero hd hg'
  · filter_upwards [hg.continuousAt.eventually he,continuousAt_id.eventually_ne hw,
      hj.continuousAt.eventually_ne hi] with v hv h₁ h₂
    rw [(S t ht).domains.exactBoundary,mem_preimage,show g v = (j v - (S t ht).domains.a i)⁻¹ from rfl,omittedPoint_eq t h₂] at hv
    rw [omittedPoint_inverse t a (show v ≠ 0 from h₁)]
    exact hv


/-- At each boundary point the two transported logarithms have the
same singular part. The difference tends to zero from either side. -/
theorem motion_trace (hc : point ![0,0,1] ∉ M) (hz : z ∉ badParameters F M)
    (ht : t ∈ ball z A.r) (ho : t ∉ badParameters F M)
    (hw : w ∈ A.W) (hm : omittedPoint z a w ∈ M) :
    Tendsto (fun v => A.logDensity t v - A.logDensity z v)
      (𝓝[{v | omittedPoint z a v ∉ M}] w) (𝓝 0) := by
  rcases eq_or_neBot (𝓝[{v | omittedPoint z a v ∉ M}] w) with h | h
  · rw [h]
    exact tendsto_bot
  let g (v : ℂ) := A.T (t,v)
  have hg : AnalyticAt ℂ g w := A.fiber_hol ht hw
  have hg' : deriv g w ≠ 0 := (A.fiber_deriv ht hw).trans_ne (A.vertical t ht w hw)
  have he (v : ℂ) (hv : v ∈ A.W) :
      omittedPoint t a (g v) ∈ M ↔ omittedPoint z a v ∈ M := A.boundary t ht v hv
  have h₁ := (he w hw).mpr hm
  have h₂ : Tendsto g (𝓝[{v | omittedPoint z a v ∉ M}] w)
      (𝓝[{v | omittedPoint t a v ∉ M}] (g w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,(A.opened.eventually_mem hw).filter_mono
      nhdsWithin_le_nhds] with v hv hv'
    exact fun hx => hv ((he v hv').mp hx)
  obtain ⟨f,hf,hd,hf'⟩ := S.local_straight hc ho h₂.neBot h₁
  have h₃ : deriv (f ∘ g) w ≠ 0 := by
    rw [deriv_comp w hf.differentiableAt hg.differentiableAt]
    exact mul_ne_zero hd hg'
  have h₄ : ∀ᶠ v in 𝓝 w, omittedPoint z a v ∈ M ↔ ((f ∘ g) v).im = 0 := by
    filter_upwards [hg.continuousAt.eventually hf',A.opened.eventually_mem hw] with v hv hv'
    exact (he v hv').symm.trans hv
  have hl := ((S.local_trace a hc ho h₁ hf hd hf').comp h₂).sub
    (S.local_trace a hc hz hm (hf.comp hg) h₃ h₄)
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [(A.opened.eventually_mem hw).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually hf.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually (hf.deriv.continuousAt.eventually_ne hd)).filter_mono
      nhdsWithin_le_nhds] with v hv ha hn
  have hdz : omittedP F z a v ≠ 0 := by
    have hp := A.regular z (mem_ball_self A.pos) v hv
    rw [A.initial v hv] at hp
    exact hp
  have hdt : omittedP F t a (g v) ≠ 0 := A.regular t ht v hv
  have hT := A.vertical t ht v hv
  have hD : deriv g v = fderiv ℂ A.T (t,v) (0,1) := A.fiber_deriv ht hv
  rw [A.initial_density hv]
  change S.localU a (t,g v) - straightProfile f (omittedP F t a) (g v) -
      (S.localU a (z,v) - straightProfile (f ∘ g) (omittedP F z a) v) =
    S.localU a (t,g v) + Real.log ‖omittedP F t a (g v) * fderiv ℂ A.T (t,v) (0,1)‖ -
      (S.localU a (z,v) + Real.log ‖omittedP F z a v‖)
  rw [straightProfile,straightProfile,
    deriv_comp v ha.differentiableAt (A.fiber_hol ht hv).differentiableAt,hD,
    Function.comp_apply,norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hT),
    Real.log_mul (norm_ne_zero_iff.mpr hdt) (norm_ne_zero_iff.mpr hT)]
  ring

end SolvedPencil
end Levi.ConePencil
