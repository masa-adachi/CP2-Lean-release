import Levi.DiskCurvature

/-!
# Gradient localization from only the two larger disks

Precompose the overlap by a centered covering disk π of the first
domain. On each fixed ball of radius s < 1 its image eventually lies
in the overlap, and the restricted centered disk is explicit. Thus
no uniformization hypothesis for an intersection is needed.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
open scoped ContDiff

local notation "𝔻" => ball (0:ℂ) 1
variable {x p : ℂ} {s D D' : ℝ} {Ω W U V : Set ℂ} {π G H : ℂ → ℂ} {h : ℂ → ℝ}

theorem centered_ball (hs : 0 < s) :
    UniformizedAt (ball (0:ℂ) s) 0 ∧ diskDensity (ball (0:ℂ) s) 0 = 2/s := by
  let F := fun z : ℂ => z * (s:ℂ)
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hf : DiskAt (ball 0 s) 0 F := by
    refine ⟨zero_mul _,differentiableOn_id.mul_const _,?_⟩
    intro z hz
    rw [mem_ball_zero_iff,show F z = _ from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs]
    exact mul_lt_of_lt_one_left hs (mem_ball_zero_iff.mp hz)
  have hl : LiftsAtAllCenters (ball 0 s) F := by
    intro z _ g hg
    refine ⟨fun y => g y / (s:ℂ), ⟨by rw [hg.center]; exact mul_div_cancel_right₀ z hn,
      hg.hol.div_const _,?_⟩,fun y _ => div_mul_cancel₀ _ hn⟩
    intro y hy
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (div_lt_one hs).mpr (mem_ball_zero_iff.mp (hg.image hy))
  have hd : deriv F 0 = s := (hasDerivAt_mul_const _).deriv
  have hu : UniformizedAt (ball (0:ℂ) s) 0 := ⟨F,hf,hl,by rwa [hd]⟩
  have hh := hl.pullback hf (mem_ball_self one_pos) (by rwa [hd])
  rw [hd,hf.center,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hh
  refine ⟨hu,(eq_div_iff hs.ne').mpr ?_⟩
  simpa using hh

theorem diskDensity_unit {a : ℂ} (ha : a ∈ 𝔻) :
    diskDensity 𝔻 a = 2 / (1 - ‖a‖^2) := by
  have hd : DiskAt 𝔻 0 id := ⟨rfl,differentiableOn_id,fun _ h => h⟩
  have hl : LiftsAtAllCenters 𝔻 id := fun _ _ g hg => ⟨g,hg,fun _ _ => rfl⟩
  simpa using hl.pullback hd ha (by simp)

private theorem conformal_norm (hπ : DifferentiableAt ℂ π 0) (hnπ : deriv π 0 ≠ 0)
    (hh : DifferentiableAt ℝ h (π 0)) :
    ‖fderiv ℝ h (π 0)‖ * ‖deriv π 0‖ ≤ ‖fderiv ℝ (h ∘ π) 0‖ := by
  rw [← le_div_iff₀ (norm_pos_iff.mpr hnπ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let v := w / deriv π 0
  have he : fderiv ℝ (h ∘ π) 0 v = fderiv ℝ h (π 0) w := by
    rw [(hh.hasFDerivAt.comp 0 (hπ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
    change fderiv ℝ h (π 0) (v * deriv π 0) = _
    rw [div_mul_cancel₀ _ hnπ]
  rw [← he]
  apply ((fderiv ℝ (h ∘ π) 0).le_opNorm v).trans_eq
  rw [show v = _ from rfl,norm_div]
  ring

/-- A fixed smaller disk gives a uniform distortion bound without a
covering assumption on the smaller target. -/
theorem restricted_gradient (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen (Ω ∩ U)) (hsx : UniformizedAt Ω x) (ht : UniformizedAt W (G x))
    (hg : DifferentiableOn ℂ G (Ω ∩ U)) (hm : MapsTo G (Ω ∩ U) W) (hng : deriv G x ≠ 0)
    (hv : ∀ f, DiskAt Ω x f → MapsTo f (ball (0:ℂ) s) U)
    (he : h = fun y => Real.log (diskDensity W (G y) * ‖deriv G y‖ / diskDensity Ω y)) :
    ‖fderiv ℝ h x‖ / diskDensity Ω x ≤
      (distortion (diskDensity W (G x) * ‖deriv G x‖ / diskDensity Ω x * s) +
       distortion s) * s⁻¹ / 2 := by
  obtain ⟨π,hπ,hL,hnπ,hpb⟩ := hsx.local_pullback
  have hsub : ball (0:ℂ) s ⊆ 𝔻 := ball_subset_ball hs'.le
  have him : MapsTo π (ball (0:ℂ) s) (Ω ∩ U) :=
    fun _ hy => ⟨hπ.image (hsub hy),hv π hπ hy⟩
  have h0 : (0:ℂ) ∈ ball (0:ℂ) s := mem_ball_self hs
  have hn0 : 𝔻 ∈ 𝓝 (0:ℂ) := isOpen_ball.mem_nhds (hsub h0)
  have hx : x ∈ Ω ∩ U := hπ.center ▸ him h0
  have hG : DifferentiableOn ℂ (G ∘ π) (ball (0:ℂ) s) :=
    hg.comp (hπ.hol.mono hsub) him
  have hF : ∀ z ∈ ball (0:ℂ) s, deriv (G ∘ π) z = deriv G (π z) * deriv π z :=
    fun z hz => deriv_comp z (hg.differentiableAt (ho.mem_nhds (him hz)))
      (hπ.hol.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
  have hF0 : deriv (G ∘ π) 0 = deriv G x * deriv π 0 := by rw [hF 0 h0,hπ.center]
  have hnG : deriv (G ∘ π) 0 ≠ 0 := hF0 ▸ mul_ne_zero hng hnπ
  have htp : UniformizedAt W ((G ∘ π) 0) := by rwa [Function.comp_apply,hπ.center]
  let f := fun z => Real.log
    (diskDensity W ((G ∘ π) z) * ‖deriv (G ∘ π) z‖ / diskDensity 𝔻 z)
  have hres := (overlap_gradient_estimate (h := f) isOpen_ball hsub htp
    (centered_ball one_pos).1 (centered_ball hs).1 hG (hm.comp him) hnG rfl).2
  have heq : h ∘ π =ᶠ[𝓝 0] f := by
    have hdp := hπ.hol.deriv isOpen_ball
    filter_upwards [ball_mem_nhds (0:ℂ) hs,hpb,
      (hdp.continuousOn.continuousAt hn0).eventually_ne hnπ] with z hz hp hd
    rw [he]
    dsimp only [Function.comp_apply,f]
    rw [hF z hz,norm_mul,diskDensity_unit (hsub hz),← hp,← mul_assoc,
      mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hd)]
  have hn : DifferentiableAt ℝ h x :=
    (disk_overlap_equation hsx ht (hg.analyticAt (ho.mem_nhds hx)) hng he).1.differentiableAt
      (by simp)
  have hchain := conformal_norm (hπ.hol.differentiableAt hn0) hnπ
    (show DifferentiableAt ℝ h (π 0) by rwa [hπ.center])
  rw [hπ.center,heq.fderiv_eq] at hchain
  rw [hF0,Function.comp_apply,hπ.center,norm_mul,(centered_ball hs).2,
    (centered_ball one_pos).2,div_one] at hres
  have hr : 2 / (2/s) = s := by rw [div_div_eq_mul_div]; ring
  have hr' : 2 / s / 2 = s⁻¹ := by ring
  have he' : diskDensity W (G x) * (‖deriv G x‖ * ‖deriv π 0‖) / (2/s) =
      diskDensity W (G x) * ‖deriv G x‖ / diskDensity Ω x * s := by
    rw [hπ.density hL,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  rw [hr,hr',he'] at hres
  apply le_trans _ hres
  rw [hπ.density hL,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right hchain zero_le_two

/-- Normalized gradient convergence in Lemma 3.2 under lifting on the two original
domains, with no separate uniformization of the overlap. -/
theorem disk_overlap_gradient_of_lifts
    (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (ho' : IsOpen W) (hq : G p ∉ W) (hb' : W ⊆ ball (G p) D')
    (hu : U ∈ 𝓝 p) (hu' : IsOpen U) (hv : V ∈ 𝓝 (G p)) (hc : ContinuousAt G p)
    (hg : DifferentiableOn ℂ G (Ω ∩ U)) (hm : MapsTo G (Ω ∩ U) (W ∩ V))
    (hh : DifferentiableOn ℂ H (W ∩ V)) (hn : MapsTo H (W ∩ V) (Ω ∩ U))
    (hi : LeftInvOn H G (Ω ∩ U))
    (hw : ∀ x ∈ W, UniformizedAt W x) (hs : ∀ x ∈ Ω, UniformizedAt Ω x)
    (he : h = fun x => Real.log (diskDensity W (G x) * ‖deriv G x‖ / diskDensity Ω x)) :
    Tendsto (fun x => ‖fderiv ℝ h x‖ / diskDensity Ω x) (𝓝[Ω] p) (𝓝 0) := by
  have hev : ∀ᶠ x in 𝓝[Ω] p, x ∈ Ω ∩ U ∧ deriv G x ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu,
      (hc.tendsto.eventually (eventually_mem_nhds_iff.mpr hv)).filter_mono nhdsWithin_le_nhds]
      with x hx hx' hy
    have hxU := (ho.inter hu').mem_nhds (show x ∈ Ω ∩ U from ⟨hx,hx'⟩)
    have hyV := inter_mem (ho'.mem_nhds (hm ⟨hx,hx'⟩).1) hy
    have hcomp := (hh.differentiableAt hyV).hasDerivAt.comp x (hg.differentiableAt hxU).hasDerivAt
    have heq : id =ᶠ[𝓝 x] H ∘ G := by
      filter_upwards [hxU] with z hz
      exact (hi hz).symm
    have hmul := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id x)
    refine ⟨⟨hx,hx'⟩,fun hzero => ?_⟩
    rw [hzero,mul_zero] at hmul
    exact zero_ne_one hmul
  have hα : Tendsto (fun x => diskDensity W (G x) * ‖deriv G x‖ / diskDensity Ω x)
      (𝓝[Ω] p) (𝓝 1) := by
    have he' := (disk_overlap_log ho hp hb ho' hq hb' hu hv hc hg hm hh hn hi).rexp
    rw [Real.exp_zero] at he'
    apply he'.congr'
    filter_upwards [hev] with x hx
    exact Real.exp_log (div_pos (mul_pos (diskDensity_pos hq hb' (ho'.mem_nhds (hm hx.1).1))
      (norm_pos_iff.mpr hx.2)) (diskDensity_pos hp hb (ho.mem_nhds hx.1.1)))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hneg
    filter_upwards [hev] with x hx
    exact hneg.trans_le (div_nonneg (norm_nonneg _) (diskDensity_pos hp hb
      (ho.mem_nhds hx.1.1)).le)
  · intro ε hε
    let B := fun a s : ℝ => (distortion (a*s) + distortion s) * s⁻¹ / 2
    have hB : ContinuousAt (B 1) 1 := by
      dsimp only [B,distortion]
      fun_prop (disch := norm_num)
    have hB1 : B 1 1 < ε := by simpa [B,distortion] using hε
    have ht : ∀ᶠ s in 𝓝[<] (1:ℝ), B 1 s < ε ∧ 0 < s :=
      ((hB.tendsto.eventually (gt_mem_nhds hB1)).and
        (eventually_gt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,⟨hBs,hspos⟩,hs'⟩ := (ht.and eventually_mem_nhdsWithin).exists
    have hlt : s < 1 := hs'
    have ha : ContinuousAt (fun a => B a s) 1 := by
      dsimp only [B,distortion]
      fun_prop (disch := norm_num [hspos.ne'])
    filter_upwards [hev,eventually_maps_subdisk hp hb hu hspos hlt,
      (ha.tendsto.comp hα).eventually (gt_mem_nhds hBs)] with x hx hv' h'
    exact lt_of_le_of_lt (restricted_gradient hspos hlt (ho.inter hu') (hs _ hx.1.1)
      (hw _ (hm hx.1).1) hg (hm.mono_right inter_subset_left) hx.2 hv' he) h'

end Levi.Transverse
