import Levi.Plane
import Levi.OverlapGradient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The curvature equation for the transverse disk density

Use a local inverse of a nonsingular centered uniformizing disk. The norm
of the derivative contributes a harmonic logarithm. At the chosen point
the inverse vanishes, so the other term has a particularly simple Hessian.
The same calculation applies after a holomorphic change of coordinates.
-/
noncomputable section
namespace Levi.Transverse
open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

variable {h k : ℂ → ℝ} {f G : ℂ → ℂ} {x : ℂ} {Ω W : Set ℂ}

theorem planarLap_congr (he : h =ᶠ[𝓝 x] k) : planarLap h x = planarLap k x := by
  have hl (v : ℂ) : (fun y => fderiv ℝ h y v) =ᶠ[𝓝 x] (fun y => fderiv ℝ k y v) :=
    (he.fderiv (𝕜 := ℝ)).mono fun _ hz => DFunLike.congr_fun hz v
  unfold planarLap
  rw [(hl 1).fderiv_eq, (hl Complex.I).fderiv_eq]

theorem planarLap_const_add (r : ℝ) :
    planarLap (fun z => r + h z) x = planarLap h x := by
  simp only [planarLap, fderiv_const_add]

theorem planarLap_sub (hh : ContDiffAt ℝ ∞ h x) (hk : ContDiffAt ℝ ∞ k x) :
    planarLap (fun z => h z - k z) x = planarLap h x - planarLap k x := by
  have hd (v : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun w => h w - k w) z v) x =
      fderiv ℝ (fun z => fderiv ℝ h z v) x - fderiv ℝ (fun z => fderiv ℝ k z v) x := by
    have hv {g : ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g x) :
        DifferentiableAt ℝ (fun z => fderiv ℝ g z v) x :=
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [← fderiv_sub (hv hh) (hv hk)]
    apply EventuallyEq.fderiv_eq
    filter_upwards [(hh.of_le (m := 1) (by simp)).eventually (by simp),
      (hk.of_le (m := 1) (by simp)).eventually (by simp)] with z hz kz
    rw [fderiv_sub (hz.differentiableAt le_rfl) (kz.differentiableAt le_rfl)]
    rfl
  unfold planarLap
  rw [hd,hd,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
  ring

private theorem re_deriv (hf : DifferentiableAt ℂ f x) (v : ℂ) :
    fderiv ℝ (fun z => (f z).re) x v = (v * deriv f x).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp x (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ))
  exact DFunLike.congr_fun h.fderiv v

theorem planarLap_re (hf : AnalyticAt ℂ f x) : planarLap (fun z => (f z).re) x = 0 := by
  have hd (v : ℂ) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => (f w).re) z v) x v =
        (v * v * deriv (deriv f) x).re := by
    have he : (fun z => fderiv ℝ (fun w => (f w).re) z v) =ᶠ[𝓝 x]
        fun z => (v * deriv f z).re :=
      hf.eventually_analyticAt.mono fun _ hz => re_deriv hz.differentiableAt v
    have hh := hf.deriv.differentiableAt.hasDerivAt.const_mul v
    rw [he.fderiv_eq,re_deriv hh.differentiableAt,hh.deriv,mul_assoc]
  unfold planarLap
  rw [hd,hd,Complex.I_mul_I]
  simp

theorem planarLap_log_norm (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    planarLap (fun z => Real.log ‖f z‖) x = 0 := by
  let g := fun z => f z / f x
  have h1 : g x = 1 := div_self hn
  have ha : AnalyticAt ℂ (fun z => Complex.log (g z)) x := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hg : ContinuousAt g x := hf.continuousAt.div_const _
    filter_upwards [hf.eventually_analyticAt,hg.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (show g x ∈ _ by rw [h1]; exact Complex.one_mem_slitPlane))]
      with z hz h'
    exact (hz.differentiableAt.div_const _).clog h'
  have he : (fun z => Real.log ‖f z‖) =ᶠ[𝓝 x]
      fun z => Real.log ‖f x‖ + (Complex.log (g z)).re := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with z hz
    rw [Complex.log_re,show g z = _ from rfl,norm_div,Real.log_div (norm_ne_zero_iff.mpr hz)
      (norm_ne_zero_iff.mpr hn)]
    ring
  rw [planarLap_congr he,planarLap_const_add,planarLap_re ha]

private theorem denominator_deriv (hf : DifferentiableAt ℂ f x) (hn : 1 - ‖f x‖^2 ≠ 0)
    (v : ℂ) :
    fderiv ℝ (fun z => Real.log (1 - ‖f z‖^2)) x v =
      (1 - ‖f x‖^2)⁻¹ * (-(2 * ⟪f x, v * deriv f x⟫)) := by
  have hh := (((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq.const_sub 1).log hn)
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,
    two_smul,ContinuousLinearMap.comp_apply,innerSL_apply,two_mul]
  rfl

private theorem denominator_second (hf : AnalyticAt ℂ f x) (hz : f x = 0) (v : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => Real.log (1-‖f w‖^2)) z v) x v =
      -(2 * ‖v * deriv f x‖ ^ 2) := by
  have ht := ((hf.differentiableAt.restrictScalars ℝ).norm_sq ℝ).const_sub 1
  have hn : 1 - ‖f x‖^2 ≠ 0 := by simp [hz]
  have he : (fun z => fderiv ℝ (fun w => Real.log (1-‖f w‖^2)) z v) =ᶠ[𝓝 x]
      (fun z => (1 - ‖f z‖^2)⁻¹ * (-(2 * ⟪f z, v * deriv f z⟫))) := by
    filter_upwards [hf.eventually_analyticAt,ht.continuousAt.eventually_ne hn] with y hy hy'
    exact denominator_deriv hy.differentiableAt hy' v
  have h0 := hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h1 := ((hf.deriv.differentiableAt.const_mul v).restrictScalars ℝ).hasFDerivAt
  have hh := (ht.inv hn).hasFDerivAt.mul (((h0.inner ℝ h1).const_mul 2).neg)
  rw [he.fderiv_eq,hh.fderiv]
  simp [hz,fderivInnerCLM_apply,real_inner_self_eq_norm_sq]

theorem planarLap_denominator (hf : AnalyticAt ℂ f x) (hz : f x = 0) :
    planarLap (fun z => Real.log (1 - ‖f z‖^2)) x = -(4 * ‖deriv f x‖^2) := by
  unfold planarLap
  rw [denominator_second hf hz,denominator_second hf hz,one_mul,norm_mul,Complex.norm_I]
  ring


/-- The pullback by a holomorphic immersion has an inverse-coordinate
description at its center. Only local invertibility of the covering disk
is needed, after computing the pullback density. -/
theorem UniformizedAt.develop (h : UniformizedAt W (G x)) (hg : AnalyticAt ℂ G x)
    (hn : deriv G x ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧ deriv f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, diskDensity W (G y) * ‖deriv G y‖ =
        2 * ‖deriv f y‖ / (1 - ‖f y‖^2) := by
  obtain ⟨π,hπ,_,hnπ,he⟩ := h.local_pullback
  have ha := hπ.hol.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
  have hs : HasStrictDerivAt π (deriv π 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (ha.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
      ha.deriv.continuousAt
  have hf := hs.hasStrictFDerivAt_equiv hnπ
  let u := hs.localInverse π (deriv π 0) 0 hnπ
  have hu : AnalyticAt ℂ u (π 0) :=
    (hf.toPartialHomeomorph π).analyticAt_symm' hf.mem_toPartialHomeomorph_source ha
      hf.hasFDerivAt.fderiv
  have h0 : u (π 0) = 0 := hf.localInverse_apply_image
  have hi : ∀ᶠ y in 𝓝 (π 0), π (u y) = y := hf.eventually_right_inverse
  rw [hπ.center] at hu h0 hi
  let f := u ∘ G
  have hfa : AnalyticAt ℂ f x := hu.comp hg
  have hfe : π ∘ f =ᶠ[𝓝 x] G := hg.continuousAt.tendsto.eventually hi
  have ht : Tendsto f (𝓝 x) (𝓝 0) := by
    simpa only [f, Function.comp_apply,h0] using hfa.continuousAt.tendsto
  have hd : ∀ᶠ y in 𝓝 x, deriv G y = deriv π (f y) * deriv f y := by
    filter_upwards [hfe.eventuallyEq_nhds,ht.eventually ha.eventually_analyticAt,
      hfa.eventually_analyticAt] with y hy ha' hf'
    exact hy.deriv_eq.symm.trans (deriv_comp y ha'.differentiableAt hf'.differentiableAt)
  refine ⟨f,hfa,h0,?_,?_⟩
  · exact right_ne_zero_of_mul (hd.self_of_nhds ▸ hn)
  · filter_upwards [hd,hfe,ht.eventually he] with y hd' he' hp
    change π (f y) = G y at he'
    rw [hd',norm_mul,← mul_assoc,← he',hp]
    ring

private theorem local_curvature {ρ : ℂ → ℝ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (hn : deriv f x ≠ 0) (he : ∀ᶠ z in 𝓝 x, ρ z = 2 * ‖deriv f z‖ / (1 - ‖f z‖^2)) :
    0 < ρ x ∧ ContDiffAt ℝ ∞ (fun z => Real.log (ρ z)) x ∧
      planarLap (fun z => Real.log (ρ z)) x = ρ x ^ 2 := by
  have hx : ρ x = 2 * ‖deriv f x‖ := by simpa [h0] using he.self_of_nhds
  have ht : ContDiffAt ℝ ∞ (fun z => 1 - ‖f z‖^2) x :=
    contDiffAt_const.sub ((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℂ)
  have hm : ContDiffAt ℝ ∞ (fun z => Real.log ‖deriv f z‖) x :=
    ((hf.deriv.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hne : 1 - ‖f x‖^2 ≠ 0 := by simp [h0]
  have hlog : (fun z => Real.log (ρ z)) =ᶠ[𝓝 x]
      (fun z => Real.log 2 + Real.log ‖deriv f z‖ - Real.log (1 - ‖f z‖^2)) := by
    filter_upwards [he,ht.continuousAt.eventually_ne hne,hf.deriv.continuousAt.eventually_ne hn]
      with z hz h₁ h₂
    have hpos := norm_pos_iff.mpr h₂
    rw [hz,Real.log_div (by positivity) h₁,Real.log_mul (by norm_num) hpos.ne']
  have hu := (contDiffAt_const (c := Real.log 2)).add hm
  have hv := ht.log hne
  refine ⟨by rw [hx]; exact mul_pos zero_lt_two (norm_pos_iff.mpr hn),
    (hu.sub hv).congr_of_eventuallyEq hlog,?_⟩
  rw [planarLap_congr hlog,planarLap_sub hu hv,planarLap_const_add,
    planarLap_log_norm hf.deriv hn,planarLap_denominator hf h0,hx]
  ring

theorem UniformizedAt.log_pullback (h : UniformizedAt W (G x)) (hg : AnalyticAt ℂ G x)
    (hn : deriv G x ≠ 0) :
    0 < diskDensity W (G x) * ‖deriv G x‖ ∧
    ContDiffAt ℝ ∞ (fun z => Real.log (diskDensity W (G z) * ‖deriv G z‖)) x ∧
    planarLap (fun z => Real.log (diskDensity W (G z) * ‖deriv G z‖)) x =
      (diskDensity W (G x) * ‖deriv G x‖) ^ 2 := by
  obtain ⟨f,hf,h0,hf',he⟩ := h.develop hg hn
  exact local_curvature (ρ := fun z => diskDensity W (G z) * ‖deriv G z‖) hf h0 hf' he

/-- Equation (3.2) in transverse coordinates. -/
theorem UniformizedAt.log_density (h : UniformizedAt Ω x) :
    0 < diskDensity Ω x ∧ ContDiffAt ℝ ∞ (fun z => Real.log (diskDensity Ω z)) x ∧
    planarLap (fun z => Real.log (diskDensity Ω z)) x = diskDensity Ω x ^ 2 := by
  simpa only [id_eq,deriv_id,norm_one,mul_one] using
    h.log_pullback (G := id) analyticAt_id (by simp)


theorem UniformizedAt.smooth_pullback (h : UniformizedAt W (G x)) (hg : AnalyticAt ℂ G x)
    (hn : deriv G x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => diskDensity W (G y) * ‖deriv G y‖) x := by
  obtain ⟨f,hf,h0,hf',he⟩ := h.develop hg hn
  have ht : ContDiffAt ℝ ∞ (fun z => 1 - ‖f z‖^2) x :=
    contDiffAt_const.sub ((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℂ)
  have hm : ContDiffAt ℝ ∞ (fun z => ‖deriv f z‖) x :=
    (hf.deriv.contDiffAt.restrict_scalars ℝ).norm ℂ hf'
  have hd := ((contDiffAt_const (c := (2:ℝ))).mul hm).div ht (by simp [h0])
  exact hd.congr_of_eventuallyEq he

theorem UniformizedAt.smooth_density (h : UniformizedAt Ω x) :
    ContDiffAt ℝ ∞ (diskDensity Ω) x := by
  simpa only [id_eq,deriv_id,norm_one,mul_one] using
    h.smooth_pullback (G := id) analyticAt_id (by simp)

/-- Equation (3.4) for the actual logarithmic overlap error. -/
theorem disk_overlap_equation (hΩ : UniformizedAt Ω x) (hW : UniformizedAt W (G x))
    (hg : AnalyticAt ℂ G x) (hn : deriv G x ≠ 0)
    (he : h = fun y => Real.log (diskDensity W (G y) * ‖deriv G y‖ / diskDensity Ω y)) :
    ContDiffAt ℝ ∞ h x ∧
      planarLap h x = diskDensity Ω x ^ 2 * (Real.exp (2 * h x) - 1) := by
  obtain ⟨ha,hs,hl⟩ := hΩ.log_density
  obtain ⟨ha',hs',hl'⟩ := hW.log_pullback hg hn
  have hsub : h =ᶠ[𝓝 x] (fun y => Real.log (diskDensity W (G y) * ‖deriv G y‖) -
      Real.log (diskDensity Ω y)) := by
    filter_upwards [hΩ.smooth_density.continuousAt.eventually_ne ha.ne',
      (hW.smooth_pullback hg hn).continuousAt.eventually_ne ha'.ne'] with y hy hy'
    exact (congrFun he y).trans (Real.log_div hy' hy)
  refine ⟨(hs'.sub hs).congr_of_eventuallyEq hsub,?_⟩
  rw [planarLap_congr hsub,planarLap_sub hs' hs,hl,hl',he,two_mul,Real.exp_add,
    Real.exp_log (div_pos ha' ha)]
  field_simp
  ring

end Levi.Transverse
