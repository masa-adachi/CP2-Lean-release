import Levi.Localization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First derivatives of transverse overlap errors

A centered lift of a disk has almost maximal first derivative in the limit.
A second-order Schwarz estimate then forces its second derivative to zero.
This replaces the interior gradient estimate in Lemma 3.2. Uniformization
is supplied by centered disks with the disk-lifting property. We derive
the metric pullback by recentering with Möbius transformations.
-/

noncomputable section
namespace Levi.Transverse
open Set Filter Metric Topology
open scoped ComplexConjugate RealInnerProductSpace

local notation "𝔻" => ball (0 : ℂ) 1

private theorem in_disk : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos

private theorem dslope_second {f : ℂ → ℂ} (hf : DiskAt 𝔻 0 f) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  let g := dslope f 0
  have hg := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds in_disk)).mpr hf.hol
  have he : (fun z => g z + z * deriv g z) =ᶠ[𝓝 0] deriv f := by
    have hh : f = fun z => z * g z := by
      funext z
      simpa [g,hf.center] using (sub_smul_dslope f 0 z).symm
    filter_upwards [isOpen_ball.mem_nhds in_disk] with z hz
    have hd := ((hasDerivAt_id' z).mul (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    rw [hh]
    simpa only [one_mul] using hd.symm
  have h0 := hg.differentiableAt (isOpen_ball.mem_nhds in_disk)
  have h1 := (hg.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds in_disk)
  rw [← he.deriv_eq]
  simpa [g,two_mul] using (h0.hasDerivAt.add ((hasDerivAt_id' 0).mul h1.hasDerivAt)).deriv

theorem DiskAt.second_estimate {f : ℂ → ℂ} (hf : DiskAt 𝔻 0 f) :
    ‖deriv f 0‖ * ‖deriv (deriv f) 0‖ ≤ 4 * (1-‖deriv f 0‖^2) := by
  let g := dslope f 0
  let a := deriv f 0
  have hg := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds in_disk)).mpr hf.hol
  have hb (z : ℂ) (hz : z ∈ 𝔻) : ‖g z‖ ≤ 1 := by
    simpa only [g,div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf.hol
      (show MapsTo f 𝔻 (ball (f 0) 1) by rw [hf.center]; exact hf.image) hz
  have ha : ‖a‖ ≤ 1 := by simpa [g,a] using hb 0 in_disk
  rw [dslope_second hf,norm_mul,Complex.norm_two]
  change ‖a‖ * (2 * ‖deriv g 0‖) ≤ 4 * (1-‖a‖^2)
  suffices hh : ∀ ε : ℝ, 0 < ε → ‖a‖ * ‖deriv g 0‖ ≤ 2*(1+ε-‖a‖^2) by
    by_contra! hn
    let ε := (‖a‖ * (2 * ‖deriv g 0‖) - 4 * (1-‖a‖^2))/8
    have hε : 0 < ε := div_pos (sub_pos.mpr hn) (by norm_num)
    have := hh ε hε
    unfold ε at this
    linarith
  intro ε hε
  let H := fun z => ((1+ε:ℝ):ℂ) - conj a * g z
  have hr : 0 < 1+ε-‖a‖^2 := by nlinarith [norm_nonneg a]
  have h0 : H 0 = ((1+ε-‖a‖^2:ℝ):ℂ) := by
    simp only [H,g,dslope_same,Complex.ofReal_sub,← Complex.normSq_eq_norm_sq]
    rw [mul_comm,show deriv f 0 = a from rfl,Complex.mul_conj]
  have hp (z : ℂ) (hz : z ∈ 𝔻) : 0 < (H z).re := by
    have hm := Complex.re_le_norm (conj a * g z)
    rw [norm_mul,Complex.norm_conj] at hm
    have := hm.trans ((mul_le_of_le_one_right (norm_nonneg _) (hb _ hz)).trans ha)
    simp only [H,Complex.sub_re,Complex.ofReal_re]
    linarith
  have hd : DifferentiableOn ℂ H 𝔻 := (hg.const_mul _).const_sub _
  have hH := (half_plane hr h0 hd hp).1
  have he : HasDerivAt H (-(conj a * deriv g 0)) 0 :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds in_disk)).hasDerivAt.const_mul (conj a)).const_sub _
  rwa [he.deriv,norm_neg,norm_mul,Complex.norm_conj] at hH

def chartLog (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log (‖deriv f z‖^2) / 2 - Real.log (1-‖f z‖^2)

def distortion (r : ℝ) : ℝ := 4 * (1-r^2) / r^2

private theorem chart_derivative {f : ℂ → ℂ} (hf : DiskAt 𝔻 0 f) (hn : deriv f 0 ≠ 0)
    {u : ℝ → ℂ} {v : ℂ} (hu : u 0 = 0) (hd : HasDerivAt u v 0) :
    ∃ b : ℝ, HasDerivAt (chartLog f ∘ u) b 0 ∧ |b| ≤ distortion ‖deriv f 0‖ * ‖v‖ := by
  have h0 := (hf.hol.differentiableAt (isOpen_ball.mem_nhds in_disk)).hasDerivAt
  have h1 := ((hf.hol.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds in_disk)).hasDerivAt
  have ha := (h1.scomp_of_eq 0 hd hu.symm).norm_sq
  have hb := (h0.scomp_of_eq 0 hd hu.symm).norm_sq
  have hz : HasDerivAt (fun t => 1 - ‖f (u t)‖^2) 0 0 := by
    simpa [hu,hf.center,Function.comp_def] using hb.const_sub 1
  have hlog := hz.log (by simp [hu,hf.center])
  have he := ((ha.log (by simp [hu,hn])).div_const 2).sub hlog
  refine ⟨_,he,?_⟩
  simp only [Function.comp_apply,hu,zero_div,sub_zero,smul_eq_mul]
  rw [abs_div,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sq_nonneg ‖deriv f 0‖)]
  have hh := abs_real_inner_le_norm (deriv f 0) (v * deriv (deriv f) 0)
  rw [norm_mul] at hh
  have hm : 0 < ‖deriv f 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  unfold distortion
  rw [div_mul_eq_mul_div,div_div]
  apply (div_le_div_iff₀ (by positivity) hm).mpr
  have hh' : |⟪deriv f 0, v * deriv (deriv f) 0⟫| ≤ 4 * (1-‖deriv f 0‖^2) * ‖v‖ :=
    hh.trans (by
      rw [mul_left_comm, mul_comm ‖v‖]
      exact mul_le_mul_of_nonneg_right hf.second_estimate (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hh' hm.le]

variable {f g π : ℂ → ℂ} {x : ℂ} {h : ℂ → ℝ}

private theorem chart_op_norm (hf : DiskAt 𝔻 0 f) (hn : deriv f 0 ≠ 0)
    (hg : DiskAt 𝔻 0 g) (hm : deriv g 0 ≠ 0)
    (hp : HasDerivAt π (deriv π 0) 0) (hp0 : π 0 = x) (hnp : deriv π 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 0, h (π z) = chartLog f z - chartLog g z)
    (hh : DifferentiableAt ℝ h x) :
    ‖fderiv ℝ h x‖ ≤
      (distortion ‖deriv f 0‖ + distortion ‖deriv g 0‖) / ‖deriv π 0‖ := by
  have nonneg {F : ℂ → ℂ} (ha : DiskAt 𝔻 0 F) : 0 ≤ distortion ‖deriv F 0‖ := by
    have hb := Complex.norm_deriv_le_one_of_mapsTo_ball ha.hol ha.image ha.center one_pos
    exact div_nonneg (mul_nonneg (by norm_num) (by nlinarith [norm_nonneg (deriv F 0)]))
      (sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (add_nonneg (nonneg hf) (nonneg hg)) (norm_nonneg _))
  intro w
  let v := w / deriv π 0
  let u := fun t : ℝ => t • v
  have hu : u 0 = 0 := zero_smul _ _
  have hd : HasDerivAt u v 0 := by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  obtain ⟨b,hb,hb'⟩ := chart_derivative hf hn hu hd
  obtain ⟨c,hc,hc'⟩ := chart_derivative hg hm hu hd
  have hpu : HasDerivAt (π ∘ u) w 0 := by
    simpa only [smul_eq_mul,v, div_mul_cancel₀ _ hnp]
      using hp.scomp_of_eq 0 hd hu.symm
  have hder := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpu (by simp [hu,hp0])
  have heq : h ∘ (π ∘ u) =ᶠ[𝓝 0] (fun t => (chartLog f ∘ u) t - (chartLog g ∘ u) t) :=
    (show Tendsto u (𝓝 0) (𝓝 0) from hu ▸ hd.continuousAt.tendsto).eventually he
  have hval := hder.unique ((hb.sub hc).congr_of_eventuallyEq heq)
  rw [hval,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add hb' hc').trans_eq ?_)
  rw [← add_mul,show v = _ from rfl,norm_div]
  ring


variable {Ω A W : Set ℂ} {G : ℂ → ℂ}

private def shift (a z : ℂ) := (z+a) / (z * conj a + 1)

private theorem shift_lt {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖z+a‖ < ‖z * conj a + 1‖ := by
  have hi : ‖z * conj a + 1‖^2 - ‖z+a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have hp (u : ℂ) (hu : u ∈ 𝔻) : 0 < 1-‖u‖^2 := by
    nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]
  nlinarith [mul_pos (hp a ha) (hp z hz), norm_nonneg (z+a), norm_nonneg (z * conj a + 1)]

private theorem shift_ne {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    z * conj a + 1 ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (shift_lt ha hz))

private theorem shift_disk {a : ℂ} (ha : a ∈ 𝔻) : DiskAt 𝔻 a (shift a) := by
  refine ⟨by simp [shift], ?_, ?_⟩
  · exact (differentiableOn_id.add_const a).div
      ((differentiableOn_id.mul_const (conj a)).add_const 1) (fun _ hz => shift_ne ha hz)
  · intro z hz
    rw [mem_ball_zero_iff,shift,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (shift_ne ha hz))).mpr (shift_lt ha hz)

private theorem shift_deriv {a : ℂ} (ha : a ∈ 𝔻) :
    ‖deriv (shift a) 0‖ = 1-‖a‖^2 := by
  have hp : 0 < 1-‖a‖^2 := by nlinarith [mem_ball_zero_iff.mp ha,norm_nonneg a]
  have h := (((hasDerivAt_id' (0:ℂ)).add_const a).div
    (((hasDerivAt_id' (0:ℂ)).mul_const (conj a)).add_const 1) (shift_ne ha in_disk)).deriv
  have he : deriv (shift a) 0 = ((1-‖a‖^2:ℝ):ℂ) := by
    change deriv (fun z => (z+a) / (z*conj a + 1)) 0 = _
    rw [h]
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

private theorem shift_symm {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    shift a (shift (-a) z) = z := by
  have hma : -a ∈ 𝔻 := by simpa using ha
  have hn := shift_ne ha ((shift_disk hma).image hz)
  have hn' := shift_ne hma hz
  rw [shift,div_eq_iff hn]
  simp only [shift, map_neg,mul_neg,neg_add_eq_sub] at hn' ⊢
  field_simp [hn']
  ring

/-- Any disk with prescribed center in the target lifts through the given
preimage in the chart. Only points in the component of that preimage matter. -/
def LiftsAtAllCenters (Ω : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ a ∈ 𝔻, ∀ g, DiskAt Ω (F a) g → ∃ φ, DiskAt 𝔻 a φ ∧ EqOn (F ∘ φ) g 𝔻

theorem LiftsAtAllCenters.pullback {F : ℂ → ℂ} (hl : LiftsAtAllCenters Ω F)
    (hf : DiskAt Ω x F) {a : ℂ} (ha : a ∈ 𝔻) (hd : deriv F a ≠ 0) :
    diskDensity Ω (F a) * ‖deriv F a‖ = 2 / (1-‖a‖^2) := by
  have hs := shift_disk ha
  have hm : DiskAt Ω (F a) (F ∘ shift a) :=
    ⟨by simp [hs.center], hf.hol.comp hs.hol hs.image, hf.image.comp hs.image⟩
  have hL : LiftsDisks Ω (F a) (F ∘ shift a) := by
    intro g hg
    obtain ⟨φ,hφ,he⟩ := hl a ha g hg
    have hms := shift_disk (show -a ∈ 𝔻 by simpa using ha)
    refine ⟨shift (-a) ∘ φ,
      ⟨by simp [hφ.center,shift],hms.hol.comp hφ.hol hφ.image,hms.image.comp hφ.image⟩,?_⟩
    intro z hz
    simp only [Function.comp_apply, shift_symm ha (hφ.image hz)]
    exact he hz
  rw [hm.density hL,deriv_comp _ (hf.hol.differentiableAt
    (isOpen_ball.mem_nhds (hs.image in_disk))) (hs.hol.differentiableAt
    (isOpen_ball.mem_nhds in_disk)),norm_mul,hs.center,shift_deriv ha]
  rw [← div_div,div_right_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]

/-- A centered nonsingular holomorphic disk that lifts all analytic disks
through its points, as supplied by disk uniformization. -/
def UniformizedAt (Ω : Set ℂ) (x : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DiskAt Ω x F ∧ LiftsAtAllCenters Ω F ∧ deriv F 0 ≠ 0

theorem UniformizedAt.local_pullback (h : UniformizedAt Ω x) :
    ∃ F : ℂ → ℂ, DiskAt Ω x F ∧ LiftsDisks Ω x F ∧ deriv F 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), diskDensity Ω (F z) * ‖deriv F z‖ = 2 / (1 - ‖z‖^2) := by
  obtain ⟨F,hF,hL,hd⟩ := h
  refine ⟨F,hF,?_,hd,?_⟩
  · intro g hg
    rw [← hF.center] at hg
    exact hL _ in_disk _ hg
  · have hc := (hF.hol.deriv isOpen_ball).continuousOn.continuousAt
      (isOpen_ball.mem_nhds in_disk)
    filter_upwards [isOpen_ball.mem_nhds in_disk,hc.eventually_ne hd] with a ha hda
    exact hL.pullback hF ha hda

private theorem lift_log (ho : IsOpen A)
    (ht : UniformizedAt W (G x))
    (hπ : DiskAt A x π) (hnπ : deriv π 0 ≠ 0)
    (hg : DifferentiableOn ℂ G A) (hm : MapsTo G A W) (hng : deriv G x ≠ 0) :
    ∃ f, DiskAt 𝔻 0 f ∧ deriv f 0 ≠ 0 ∧
      ‖deriv f 0‖ = diskDensity W (G x) * ‖deriv G x‖ * ‖deriv π 0‖ / 2 ∧
      ∀ᶠ z in 𝓝 (0:ℂ),
        0 < diskDensity W (G (π z)) * ‖deriv G (π z)‖ * ‖deriv π z‖ ∧
        Real.log (diskDensity W (G (π z)) * ‖deriv G (π z)‖ * ‖deriv π z‖) =
          Real.log 2 + chartLog f z := by
  obtain ⟨F,hF,hL,_,he⟩ := ht.local_pullback
  have hcomp : DiskAt W (G x) (G ∘ π) :=
    ⟨by simp [hπ.center],hg.comp hπ.hol hπ.image,hm.comp hπ.image⟩
  obtain ⟨f,hf,heq⟩ := hL _ hcomp
  have hnorm : ∀ᶠ z in 𝓝 (0:ℂ),
      diskDensity W (G (π z)) * ‖deriv G (π z)‖ * ‖deriv π z‖ =
        2 / (1-‖f z‖^2) * ‖deriv f z‖ := by
    have hl : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa only [hf.center] using (hf.hol.continuousOn.continuousAt
        (isOpen_ball.mem_nhds in_disk)).tendsto
    filter_upwards [hl.eventually he,isOpen_ball.mem_nhds in_disk] with z hz hzd
    have hd := (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzd)).deriv_eq
    rw [deriv_comp _ (hF.hol.differentiableAt (isOpen_ball.mem_nhds (hf.image hzd)))
      (hf.hol.differentiableAt (isOpen_ball.mem_nhds hzd)),
      deriv_comp _ (hg.differentiableAt (ho.mem_nhds (hπ.image hzd)))
      (hπ.hol.differentiableAt (isOpen_ball.mem_nhds hzd))] at hd
    have he' : F (f z) = G (π z) := heq hzd
    rw [mul_assoc,← norm_mul,← hd,norm_mul,← mul_assoc,← he',hz]
  have hval := hnorm.self_of_nhds
  simp only [hf.center,hπ.center,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,div_one] at hval
  have hx : x ∈ A := hπ.center ▸ hπ.image in_disk
  have hn : deriv f 0 ≠ 0 := by
    have hd := (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds in_disk)).deriv_eq
    rw [deriv_comp _ (hF.hol.differentiableAt (isOpen_ball.mem_nhds (hf.image in_disk)))
      (hf.hol.differentiableAt (isOpen_ball.mem_nhds in_disk)),
      deriv_comp _ (hg.differentiableAt (ho.mem_nhds (hπ.image in_disk)))
      (hπ.hol.differentiableAt (isOpen_ball.mem_nhds in_disk)),hπ.center] at hd
    intro ha
    rw [ha,mul_zero] at hd
    exact mul_ne_zero hng hnπ hd.symm
  refine ⟨f,hf,hn,by linarith only [hval],?_⟩
  have hd := (hf.hol.deriv isOpen_ball).continuousOn.continuousAt
    (isOpen_ball.mem_nhds in_disk)
  filter_upwards [hnorm,hd.eventually_ne hn,isOpen_ball.mem_nhds in_disk] with z hz hzne hzd
  have hp : 0 < 1 - ‖f z‖^2 := by
    nlinarith [mem_ball_zero_iff.mp (hf.image hzd), norm_nonneg (f z)]
  have hn' := norm_pos_iff.mpr hzne
  rw [hz]
  refine ⟨by positivity,?_⟩
  rw [Real.log_mul (by positivity) hn'.ne',Real.log_div (by norm_num) hp.ne',
    chartLog,Real.log_pow]
  push_cast
  ring

private theorem chartLog_diff (hf : DiskAt 𝔻 0 f) (hn : deriv f 0 ≠ 0) :
    DifferentiableAt ℝ (chartLog f) 0 := by
  have h0 := (hf.hol.differentiableAt (isOpen_ball.mem_nhds in_disk)).restrictScalars ℝ
  have h1 := ((hf.hol.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds in_disk)).restrictScalars ℝ
  simpa only [chartLog, div_eq_mul_inv] using (((h1.norm_sq ℝ).log (by simp [hn])).mul_const (2:ℝ)⁻¹).sub
    (((h0.norm_sq ℝ).const_sub 1).log (by simp [hf.center]))

private theorem descend_diff (hπ : DiskAt A x π) (hnπ : deriv π 0 ≠ 0)
    (hd : DifferentiableAt ℝ (h ∘ π) 0) : DifferentiableAt ℝ h x := by
  have hs : HasStrictDerivAt π (deriv π 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by
        filter_upwards [isOpen_ball.mem_nhds in_disk] with z hz
        exact (hπ.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
      ((hπ.hol.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds in_disk))
  let u := hs.localInverse π (deriv π 0) 0 hnπ
  have hu : DifferentiableAt ℝ u (π 0) :=
    (hs.to_localInverse hnπ).hasDerivAt.differentiableAt.restrictScalars ℝ
  have h0 : u (π 0) = 0 := (hs.hasStrictFDerivAt_equiv hnπ).localInverse_apply_image
  have hi : ∀ᶠ y in 𝓝 (π 0), π (u y) = y :=
    (hs.hasStrictFDerivAt_equiv hnπ).eventually_right_inverse
  have hcomp : DifferentiableAt ℝ (h ∘ π) (u (π 0)) := by rw [h0]; exact hd
  rw [← hπ.center]
  apply (hcomp.comp (π 0) hu).congr_of_eventuallyEq
  filter_upwards [hi] with y hy
  simp only [Function.comp_apply,hy]

/-- Compare both lifts from the same restricted disk. -/
theorem overlap_gradient_estimate
    (ho : IsOpen A) (hi : A ⊆ Ω) (ht : UniformizedAt W (G x))
    (hs : UniformizedAt Ω x) (ha : UniformizedAt A x)
    (hg : DifferentiableOn ℂ G A) (hm : MapsTo G A W) (hng : deriv G x ≠ 0)
    (he : h = fun y => Real.log (diskDensity W (G y) * ‖deriv G y‖ / diskDensity Ω y)) :
    DifferentiableAt ℝ h x ∧ ‖fderiv ℝ h x‖ / diskDensity Ω x ≤
      (distortion (diskDensity W (G x) * ‖deriv G x‖ / diskDensity A x) +
       distortion (diskDensity Ω x / diskDensity A x)) *
      (diskDensity A x / diskDensity Ω x) / 2 := by
  obtain ⟨π,hπ,hL,hnπ,_⟩ := ha.local_pullback
  obtain ⟨f,hf,hnf,hef,hf'⟩ := lift_log ho ht hπ hnπ hg hm hng
  obtain ⟨g,hg',hng',heg,hg''⟩ := lift_log (G := id) ho hs hπ hnπ
    differentiableOn_id (fun _ hy => hi hy) (by simp)
  simp only [id_eq,deriv_id,norm_one,mul_one] at heg hg''
  have hlink : ∀ᶠ z in 𝓝 (0:ℂ), h (π z) = chartLog f z - chartLog g z := by
    filter_upwards [hf',hg''] with z hz hz'
    simp only [he]
    have hn := right_ne_zero_of_mul hz'.1.ne'
    rw [← mul_div_mul_right _ _ hn,Real.log_div hz.1.ne' hz'.1.ne',hz.2,hz'.2]
    ring
  have hh : DifferentiableAt ℝ h x := by
    apply descend_diff hπ hnπ
    exact ((chartLog_diff hf hnf).sub (chartLog_diff hg' hng')).congr_of_eventuallyEq hlink
  refine ⟨hh,?_⟩
  have h0 := chart_op_norm hf hnf hg' hng'
    (hπ.hol.differentiableAt (isOpen_ball.mem_nhds in_disk)).hasDerivAt hπ.center hnπ hlink hh
  have hpos : 0 < diskDensity Ω x :=
    pos_of_mul_pos_left (by simpa [hπ.center] using hg''.self_of_nhds.1 :
      0 < diskDensity Ω x * ‖deriv π 0‖) (norm_nonneg _)
  apply (div_le_div_of_nonneg_right h0 hpos.le).trans_eq
  rw [hef,heg,hπ.density hL]
  have hp := norm_pos_iff.mpr hnπ
  have hd (r : ℝ) : r / (2 / ‖deriv π 0‖) = r * ‖deriv π 0‖ / 2 := by
    rw [div_div_eq_mul_div]
  rw [hd,hd]
  field_simp
  ring

variable {U V : Set ℂ} {p : ℂ} {D D' : ℝ} {H : ℂ → ℂ}

/-- Lemma 3.2, the normalized gradient tends to zero.
The disk-lifting property is needed only for the two
transverse domains and for one common restriction. -/
theorem disk_overlap_gradient
    (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (ho' : IsOpen W) (hq : G p ∉ W) (hb' : W ⊆ ball (G p) D')
    (hu : U ∈ 𝓝 p) (hu' : IsOpen U) (hv : V ∈ 𝓝 (G p)) (hc : ContinuousAt G p)
    (hg : DifferentiableOn ℂ G (Ω ∩ U)) (hm : MapsTo G (Ω ∩ U) (W ∩ V))
    (hh : DifferentiableOn ℂ H (W ∩ V)) (hn : MapsTo H (W ∩ V) (Ω ∩ U))
    (hi : LeftInvOn H G (Ω ∩ U))
    (hw : ∀ x ∈ W, UniformizedAt W x) (hs : ∀ x ∈ Ω, UniformizedAt Ω x)
    (ha : ∀ x ∈ Ω ∩ U, UniformizedAt (Ω ∩ U) x)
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
  have hκ := (disk_localization ho hp hb hu).2
  have h1 : Tendsto (fun x => diskDensity W (G x) * ‖deriv G x‖ / diskDensity (Ω ∩ U) x)
      (𝓝[Ω] p) (𝓝 1) := by
    have := hα.div hκ one_ne_zero
    rw [div_one] at this
    apply this.congr'
    filter_upwards [hev] with x hx
    exact div_div_div_cancel_right₀ (diskDensity_pos hp hb (ho.mem_nhds hx.1.1)).ne' _ _
  have h2 : Tendsto (fun x => diskDensity Ω x / diskDensity (Ω ∩ U) x)
      (𝓝[Ω] p) (𝓝 1) := by
    simpa only [Pi.inv_apply,inv_div,inv_one] using hκ.inv₀ one_ne_zero
  have hcont : ContinuousAt distortion 1 := by
    unfold distortion
    fun_prop (disch := norm_num)
  have hlim := (((hcont.tendsto.comp h1).add (hcont.tendsto.comp h2)).mul hκ).div_const 2
  rw [show distortion 1 = 0 by norm_num [distortion],zero_add,zero_mul,zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hev] with x hx
    exact div_nonneg (norm_nonneg _) (diskDensity_pos hp hb (ho.mem_nhds hx.1.1)).le
  · filter_upwards [hev] with x hx
    exact (overlap_gradient_estimate (ho.inter hu') inter_subset_left
      (hw _ (hm hx.1).1) (hs x hx.1.1) (ha _ hx.1) hg
      (hm.mono_right inter_subset_left) hx.2 he).2

end Levi.Transverse
