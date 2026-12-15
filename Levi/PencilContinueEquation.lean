import Levi.PencilSolved

/-!
# Curvature in a moving bounded frame

The frame factor restores the fiber equation after inversion. At the
center, continuity of the Laplacian extends the identity from the
punctured disk. This argument allows the coefficient to vanish there.
-/

noncomputable section
namespace Levi.ConePencil.SolvedPencil
open Levi.CP2 Levi.Transverse Filter Topology Set
open scoped Classical ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {t s w : ℂ}

/-- Expression of the reduced potential in the chart omitting a. -/
def localU (S : SolvedPencil F M) (a : ℂ) (p : ℂ × ℂ) : ℝ :=
  if p.2 = 0 then
    if h : p.1 ∉ badParameters F M then
      (S p.1 h).H (S p.1 h).domains.center.exists.choose 0
    else 0
  else S.U (p.1,p.2⁻¹+a) + Real.log ‖flipUnit d a (p.2⁻¹+a)‖

private theorem lap_sub₂ {u v : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u w)
    (hv : ContDiffAt ℝ 2 v w) :
    planarLap (fun z => u z - v z) w = planarLap u w - planarLap v w := by
  have h (a : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun x => u x - v x) z a) w =
      fderiv ℝ (fun z => fderiv ℝ u z a) w - fderiv ℝ (fun z => fderiv ℝ v z a) w := by
    have hd {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f w) :
        DifferentiableAt ℝ (fun z => fderiv ℝ f z a) w :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    rw [← fderiv_sub (hd hu) (hd hv)]
    apply EventuallyEq.fderiv_eq
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z hz hz'
    rw [fderiv_sub (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num))]
    rfl
  unfold planarLap
  rw [h,h,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
  ring

variable (S : SolvedPencil F M) (a : ℂ)

theorem localU_pull {w : ℂ} (hw : w ≠ a) :
    (fun z => S.U (t,z)) =ᶠ[𝓝 w] pullSolution d a (fun v => S.localU a (t,v)) := by
  filter_upwards [continuousAt_id.eventually_ne hw] with z hz
  have hn : z - a ≠ 0 := sub_ne_zero.mpr hz
  simp [pullSolution,localU,flipCoord,hn]

private theorem local_at_inv (ht : t ∉ badParameters F M)
    (hw : w ≠ a) (hm : affinePoint (t,w) ∉ M)
    (hsm : ContDiffAt ℝ 2 (fun v => S.localU a (t,v)) (flipCoord a w)) :
    planarLap (fun v => S.localU a (t,v)) (flipCoord a w) =
      4 * ‖omittedP F t a (flipCoord a w)‖^2 * Real.exp (2 * S.localU a (t,flipCoord a w)) := by
  let H := fun v => S.localU a (t,v)
  have hn : flipUnit d a w ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have hu : AnalyticAt ℂ (flipUnit d a) w := (analyticAt_id.sub analyticAt_const).pow _
  have hl : ContDiffAt ℝ 2 (fun z => Real.log ‖flipUnit d a z‖) w :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hm' : ContDiffAt ℝ 2 (H ∘ flipCoord a) w :=
    hsm.comp w ((flipCoord_hol hw).contDiffAt.restrict_scalars ℝ)
  have he := S.localU_pull (t := t) a hw
  have h := (S.curvature t ht w hm).2
  change planarLap (fun z => S.U (t,z)) w =
    4 * ‖F.A ![t,1,w] 2‖^2 * Real.exp (2 * S.U (t,w)) at h
  rw [planarLap_congr he,show S.U (t,w) = _ from he.eq_of_nhds,omitted_transition F t hw] at h
  change planarLap (fun z => (H ∘ flipCoord a) z - Real.log ‖flipUnit d a z‖) w =
    4 * _ * Real.exp (2 * (H (flipCoord a w) - Real.log ‖flipUnit d a w‖)) at h
  rw [lap_sub₂ hm' hl,planarLap_log_norm hu hn,sub_zero,ConeMetric.lap_comp hsm
    (flipCoord_hol hw),norm_mul,norm_mul,mul_sub,Real.exp_sub,two_mul (Real.log _),
    Real.exp_add,Real.exp_log (norm_pos_iff.mpr hn)] at h
  have hn' := norm_ne_zero_iff.mpr hn
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (flipCoord_ne hw)))
  rw [h]
  unfold H
  field_simp
  ring

private theorem point_cont (t a : ℂ) : Continuous (omittedPoint t a) := by
  have hn (z : ℂ) : omittedLift t a z ≠ 0 := by
    by_cases hz : z = 0
    · exact nonzero_of_coord (i := 2) (by simp [omittedLift,hz])
    · exact nonzero_of_coord (i := 1) (by simp [omittedLift,hz])
  have hc : Continuous (omittedLift t a) := (continuous_id.smul continuous_const).add continuous_const
  exact continuous_iff_continuousAt.mpr fun z => (continuousAt_point (hn z)).comp hc.continuousAt

/-- Curvature in any omitted-point frame, including the center s = 0. -/
theorem local_equation (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∉ M)
    (hM : IsClosed M) (hsm : ContDiffAt ℝ ∞ (fun v => S.localU a (t,v)) s) :
    planarLap (fun v => S.localU a (t,v)) s =
      4 * ‖omittedP F t a s‖^2 * Real.exp (2 * S.localU a (t,s)) := by
  let H := fun v => S.localU a (t,v)
  have hl : ContinuousAt (planarLap H) s := by
    have h (b : ℂ) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun v => fderiv ℝ H v b) y b) s :=
      (((hsm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        ).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ((h 1).add (h Complex.I)).continuousAt
  have hr : ContinuousAt (fun z => 4 * ‖omittedP F t a z‖^2 * Real.exp (2 * H z)) s :=
    (continuousAt_const.mul ((omittedP_hol F t a s).continuousAt.norm.pow 2)).mul
      (continuousAt_const.mul hsm.continuousAt).rexp
  have he : ∀ᶠ z in 𝓝 s, omittedPoint t a z ∉ M :=
    (point_cont t a).continuousAt.eventually (hM.isOpen_compl.mem_nhds hm)
  have hn : ∀ᶠ z in 𝓝[≠] s, z ≠ 0 := by
    by_cases hs : s = 0
    · subst s
      exact self_mem_nhdsWithin
    exact (continuousAt_id.eventually_ne hs).filter_mono nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
  apply (hr.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hn,he.filter_mono nhdsWithin_le_nhds,
    ((hsm.of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)).eventually
      (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hm' hsm'
  have hw : z⁻¹ + a ≠ a := by simpa using inv_ne_zero hz
  rw [omittedPoint_inverse t a hz] at hm'
  have hflip : flipCoord a (z⁻¹+a) = z := by simp [flipCoord]
  have h := S.local_at_inv a ht hw hm' (hflip.symm ▸ hsm')
  rw [hflip] at h
  exact h.symm


private theorem factor {z b : ℂ} (hz : z ≠ 0) :
    z⁻¹ + a - b = (1 + (a-b)*z) * z⁻¹ := by
  field_simp
  ring

private theorem choose_chart (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∉ M) :
    ∃ i, 1 + (a - (S t ht).domains.a i)*s ≠ 0 ∧
      s / (1 + (a - (S t ht).domains.a i)*s) ∈ (S t ht).domains.D i := by
  by_cases hs : s = 0
  · subst s
    obtain ⟨i,hi⟩ := (S t ht).domains.center.exists
    exact ⟨i,by simp,by simpa using hi⟩
  rw [omittedPoint_inverse t a hs] at hm
  obtain ⟨i,hi,hd⟩ := (S t ht).domains.covers _ hm
  have hn := sub_ne_zero.mpr hi
  rw [factor a hs] at hn hd
  rw [mul_inv_rev,inv_inv,← div_eq_mul_inv] at hd
  exact ⟨i,left_ne_zero_of_mul hn,hd⟩

private theorem local_change (ht : t ∉ badParameters F M) (i : Bool)
    (hn : 1 + (a - (S t ht).domains.a i)*s ≠ 0)
    (hi : s / (1 + (a - (S t ht).domains.a i)*s) ∈ (S t ht).domains.D i) :
    S.localU a (t,s) =
      (S t ht).H i (s / (1 + (a - (S t ht).domains.a i)*s)) -
        Real.log ‖(1 + (a - (S t ht).domains.a i)*s)^(d+2)‖ := by
  by_cases hs : s = 0
  · subst s
    simp only [zero_div] at hi
    have he := (S t ht).domains.center.unique (S t ht).domains.center.exists.choose_spec hi
    simp [localU,ht,he]
  let b := (S t ht).domains.a i
  have hc : flipCoord b (s⁻¹ + a) = s / (1 + (a-b)*s) := by
    rw [flipCoord,factor a hs,mul_inv_rev,inv_inv,div_eq_mul_inv]
  have hb : s⁻¹ + a ≠ b := sub_ne_zero.mp (by
    rw [factor a hs]
    exact mul_ne_zero hn (inv_ne_zero hs))
  have ha : (S t ht).active (s⁻¹+a) i := ⟨hb,by rw [hc]; exact hi⟩
  have he := ((S t ht).germ ha).eq_of_nhds
  have hu : flipUnit d b (s⁻¹+a) = (1+(a-b)*s)^(d+2) * flipUnit d a (s⁻¹+a) := by
    rw [flipUnit,flipUnit,factor a hs,mul_pow,add_sub_cancel_right]
  have hu' : flipUnit d a (s⁻¹+a) ≠ 0 := by simp [flipUnit,hs]
  simp only [localU,hs,if_false,U,dif_pos ht]
  rw [he,pullSolution,hc,hu,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hn))
    (norm_ne_zero_iff.mpr hu')]
  dsimp [b]
  ring

/-- Every choice of omitted point gives a smooth fiber logarithm, including
at the center. The change of coordinates has unit factor at the center. -/
theorem local_smooth (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∉ M) :
    ContDiffAt ℝ ∞ (fun v => S.localU a (t,v)) s := by
  obtain ⟨i,hn,hi⟩ := S.choose_chart a ht hm
  let b := (S t ht).domains.a i
  let u := fun z => 1 + (a-b)*z
  let f := fun z => z / u z
  have hu : AnalyticAt ℂ u s := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hf : AnalyticAt ℂ f s := analyticAt_id.div hu hn
  have hH : ContDiffAt ℝ ∞ ((S t ht).H i ∘ f) s :=
    ((S t ht).solved i).smooth _ hi |>.comp s (hf.contDiffAt.restrict_scalars ℝ)
  have hl : ContDiffAt ℝ ∞ (fun z => Real.log ‖u z^(d+2)‖) s :=
    (((hu.pow (d+2)).contDiffAt.restrict_scalars ℝ).norm ℂ (pow_ne_zero _ hn)).log
      (norm_ne_zero_iff.mpr (pow_ne_zero _ hn))
  apply (hH.sub hl).congr_of_eventuallyEq
  have hg : ∀ᶠ z in 𝓝 s, f z ∈ (S t ht).domains.D i :=
    hf.continuousAt.preimage_mem_nhds (((S t ht).domains.opened i).mem_nhds hi)
  filter_upwards [hu.continuousAt.eventually_ne hn,hg] with z hz hz'
  exact S.local_change a ht i hz hz'

end Levi.ConePencil.SolvedPencil
