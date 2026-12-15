import Levi.PencilStraightening
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Local holomorphic arclength coordinates

Straighten a real analytic boundary arc by a regular holomorphic function.
The inverse parametrization has a holomorphic extension of its speed,
obtained by reflecting the derivative and taking a local square root.
Integrating this extension gives a new straightening with derivative of
unit modulus along the boundary.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate Interval

namespace ArcLength

/-- Integration along the segment from the origin. -/
private def radial (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, z * f (z * t)

private theorem scale_mem {z : ℂ} {r t : ℝ} (hz : z ∈ closedBall (0:ℂ) r)
    (ht : t ∈ Icc (0:ℝ) 1) : z * t ∈ closedBall (0:ℂ) r := by
  rw [mem_closedBall,dist_zero_right] at hz ⊢
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hz


private def A (f : ℂ → ℂ) (z : ℂ) (t : ℝ) := z * f (z * t)
private def B (f : ℂ → ℂ) (z : ℂ) (t : ℝ) := f (z * t) + z * (deriv f (z * t) * t)
private def K (r : ℝ) := closedBall (0:ℂ) r ×ˢ Icc (0:ℝ) 1

variable {f : ℂ → ℂ} {r : ℝ} (hs : ∀ ⦃z⦄, z ∈ closedBall (0:ℂ) r → AnalyticAt ℂ f z)

include hs in
private theorem cont (p : ℂ × ℝ) (hp : p ∈ K r) :
    ContinuousAt (Function.uncurry (A f)) p ∧ ContinuousAt (Function.uncurry (B f)) p := by
  constructor
  · have h := (show AnalyticAt ℂ f _ from hs (scale_mem hp.1 hp.2)).continuousAt
    exact continuousAt_fst.mul (h.comp (f := fun q : ℂ × ℝ => q.1 * q.2) (continuousAt_fst.mul
      (continuous_ofReal.continuousAt.comp continuousAt_snd)))
  · have h := (show AnalyticAt ℂ f _ from hs (scale_mem hp.1 hp.2))
    have ht := continuous_ofReal.continuousAt.comp (continuousAt_snd (p := p))
    have hz := continuousAt_fst.mul ht
    exact (h.continuousAt.comp (f := fun q : ℂ × ℝ => q.1 * q.2) hz).add (continuousAt_fst.mul
      ((h.deriv.continuousAt.comp (f := fun q : ℂ × ℝ => q.1 * q.2) hz).mul ht))

include hs in
private theorem integ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) :
    IntervalIntegrable (A f z) volume 0 1 ∧ IntervalIntegrable (B f z) volume 0 1 := by
  have he (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) : (z,t) ∈ K r :=
    ⟨hz,by rwa [uIcc_of_le zero_le_one] at ht⟩
  constructor
  · apply ContinuousOn.intervalIntegrable
    exact fun t ht => ((cont hs _ (he t ht)).1.comp (f := fun y => (z,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    exact fun t ht => ((cont hs _ (he t ht)).2.comp (f := fun y => (z,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

include hs in
private theorem by_parts (z : ℂ) (hz' : z ∈ closedBall (0:ℂ) r) :
    (∫ t in Ioc (0:ℝ) 1, B f z t) = f z := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hy (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun u : ℝ => (u:ℂ) * f (z * u)) (B f z t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h : AnalyticAt ℂ f (z * t) := hs (scale_mem hz' ht)
    have hh := ((hasDerivAt_id' (t:ℂ)).mul
      (h.differentiableAt.hasDerivAt.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).const_mul z))).comp_ofReal
    convert hh using 1
    simp [B]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hy (integ hs z hz').2]
  simp

private theorem integral_deriv {F G : ℂ → ℝ → ℂ} {z : ℂ} {δ C : ℝ} (hδ : 0 < δ)
    (ha : ∀ᶠ x in 𝓝 z, IntervalIntegrable (F x) volume 0 1)
    (hb : IntervalIntegrable (G z) volume 0 1)
    (hc : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ ball z δ, ‖G x t‖ ≤ C)
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ ball z δ, HasDerivAt (fun y => F y t) (G x t) x) :
    HasDerivAt (fun x => ∫ t in Ioc (0:ℝ) 1, F x t) (∫ t in Ioc (0:ℝ) 1, G z t) z := by
  have ht := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  have hi : IntervalIntegrable (fun _ => C) volume 0 1 := intervalIntegrable_const
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (bound := fun _ => C) hδ
    (ha.mono fun _ hx => hx.aestronglyMeasurable) ha.self_of_nhds.1 hb.aestronglyMeasurable
    (ht.mono hc) hi.1 (ht.mono hd)).2

private theorem by_x {x : ℂ} {t : ℝ} (h : AnalyticAt ℂ f (x * t)) :
    HasDerivAt (fun y => A f y t) (B f x t) x := by
  simpa [A,B,Function.comp_def] using (hasDerivAt_id' x).mul
    (h.differentiableAt.hasDerivAt.comp x ((hasDerivAt_id' x).mul_const (t:ℂ)))

/-- Differentiation in the endpoint reduces to the fundamental theorem
of calculus for the function t ↦ t f(t z). -/
private theorem radial_deriv (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (radial f) (f z) z := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  have hk : IsCompact (K r) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.bddAbove_image
    (show ContinuousOn (fun p => ‖Function.uncurry (B f) p‖) (K r) from
      fun p hp => (cont hs p hp).2.norm.continuousWithinAt)
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  have hz' := ball_subset_closedBall hz
  rw [← by_parts hs z hz']
  refine integral_deriv (F := A f) (G := B f) (C := C) hδ ?_ (integ hs z hz').2 ?_ ?_
  · filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact (integ hs x (ball_subset_closedBall hx)).1
  · intro t ht x hx
    have hy : (x,t) ∈ K r := ⟨ball_subset_closedBall (hsub hx),ht.1.le,ht.2⟩
    exact hC ⟨(x,t),hy,rfl⟩
  · intro t ht x hx
    exact by_x (f := f) (x := x) (t := t) (hs (scale_mem (t := t) (ball_subset_closedBall (hsub hx)) ⟨ht.1.le,ht.2⟩))

private theorem reflect {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun z => conj (g (conj z))) 0 := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using continuous_conj.tendsto 0
  have hn : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (show z ≠ 0 from hz)
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hc.eventually hg.eventually_analyticAt] with z hz
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hz.differentiableAt.hasDerivAt).comp hn
  have hd : HasDerivAt (fun y => conj (g (conj y))) (conj (deriv g (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply ((continuous_conj.tendsto _).comp ht).congr
    intro y
    simp [smul_eq_mul]
  exact hd.differentiableAt

/-- Holomorphic extension of the speed of a real analytic curve. -/
private theorem speed {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hn : g 0 ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), f (conj z) = conj (f z)) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), z.im = 0 → ‖f z‖ = ‖g z‖ := by
  let B := fun z => g z * conj (g (conj z))
  have hB : AnalyticAt ℂ B 0 := hg.mul (reflect hg)
  have hs : B 0 ∈ slitPlane := by
    left
    simp only [B,map_zero,Complex.mul_conj',← Complex.ofReal_pow,ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hl : AnalyticAt ℂ log (B 0) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz
    exact differentiableAt_id.clog hz
  let f := fun z => exp (log (B z) / 2)
  have hf : AnalyticAt ℂ f 0 := ((hl.comp hB).div analyticAt_const two_ne_zero).cexp
  have he := hB.continuousAt.eventually (isOpen_slitPlane.mem_nhds hs)
  refine ⟨f,hf,exp_ne_zero _,?_,?_⟩
  · filter_upwards [he] with z hz
    have hb : B (conj z) = conj (B z) := by simp [B,mul_comm]
    simp [f,hb,Complex.log_conj (B z) (slitPlane_arg_ne_pi hz),← Complex.exp_conj,map_ofNat]
  · filter_upwards [he] with z hz hi
    have hb : f z ^ 2 = B z := by
      unfold f
      rw [sq,← exp_add,add_halves,exp_log (slitPlane_ne_zero hz)]
    have heq := congrArg norm hb
    rw [norm_pow,show B z = g z * conj (g z) by unfold B; rw [conj_eq_iff_im.mpr hi],
      norm_mul,Complex.norm_conj,← sq] at heq
    nlinarith [norm_nonneg (f z),norm_nonneg (g z)]

private theorem radial_conj {f : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝 (0:ℂ), f (conj z) = conj (f z)) :
    ∀ᶠ z in 𝓝 (0:ℂ), radial f (conj z) = conj (radial f z) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  filter_upwards [closedBall_mem_nhds (0:ℂ) hr] with z hz
  rw [radial,radial,← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he : f (conj (z * t)) = conj (f (z * t)) := hs (scale_mem hz ⟨ht.1.le,ht.2⟩)
  simpa only [map_mul,conj_ofReal] using congrArg (fun x => conj z * x) he


/-- Near zero the primitive preserves the real axis and sends no other
point to the real axis. This follows from reflection and local injectivity. -/
private theorem radial_real (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0)
    (hc : ∀ᶠ z in 𝓝 (0:ℂ), f (conj z) = conj (f z)) :
    ∀ᶠ z in 𝓝 (0:ℂ), (radial f z).im = 0 ↔ z.im = 0 := by
  have hd := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (radial_deriv hf) hf.continuousAt
  have hi := (hd.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using continuous_conj.tendsto 0
  filter_upwards [radial_conj hc,hi,ht.eventually hi] with z hz hi hj
  rw [← conj_eq_iff_im,← conj_eq_iff_im,← hz]
  constructor
  · intro he
    rw [he] at hj
    exact hj.symm.trans hi
  · exact fun he => congrArg _ he

/-- Reparametrizing the straightened real axis by arclength preserves
its exact preimage. No global injectivity of the original chart is used. -/
theorem normalize {p : ℂ} {v : ℂ → ℂ} (hv : AnalyticAt ℂ v p) (hd : deriv v p ≠ 0)
    (h₀ : v p = 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s p ∧ ∀ᶠ z in 𝓝 p,
      ((s z).im = 0 ↔ (v z).im = 0) ∧ ((v z).im = 0 → ‖deriv s z‖ = 1) := by
  have hs : HasStrictDerivAt v (deriv v p) p :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (hv.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
      hv.deriv.continuousAt
  have hi := hs.hasStrictFDerivAt_equiv hd
  let φ := hs.localInverse v (deriv v p) p hd
  have ha : AnalyticAt ℂ φ (v p) :=
    (hi.toPartialHomeomorph v).analyticAt_symm' hi.mem_toPartialHomeomorph_source
      hv hi.hasFDerivAt.fderiv
  have hn : deriv φ (v p) ≠ 0 := by
    rw [(hs.to_localInverse hd).hasDerivAt.deriv]
    exact inv_ne_zero hd
  have ht := hv.continuousAt.tendsto
  rw [h₀] at ha hn ht
  obtain ⟨f,hf,hf₀,hfc,hfn⟩ := speed ha.deriv hn
  have hf' : AnalyticAt ℂ (radial f) (v p) := by
    rw [h₀]
    exact analyticAt_iff_eventually_differentiableAt.mpr
      ((radial_deriv hf).mono fun _ h => h.differentiableAt)
  refine ⟨radial f ∘ v,hf'.comp hv,?_⟩
  have hinv : φ ∘ v =ᶠ[𝓝 p] id := hi.eventually_left_inverse
  filter_upwards [ht.eventually (radial_real hf hf₀ hfc),ht.eventually (radial_deriv hf),
    ht.eventually hfn,hv.eventually_analyticAt,ht.eventually ha.eventually_analyticAt,
    eventually_eventually_nhds.mpr hinv] with z hr hu hN hvz hφ he
  refine ⟨hr,fun h => ?_⟩
  have heq : φ ∘ v =ᶠ[𝓝 z] id := he
  have hh := hφ.differentiableAt.hasDerivAt.comp z hvz.differentiableAt.hasDerivAt
  have hprod : deriv φ (v z) * deriv v z = 1 := by
    rw [← hh.deriv,heq.deriv_eq,deriv_id]
  rw [(hu.comp z hvz.differentiableAt.hasDerivAt).deriv,norm_mul,hN h,← norm_mul,hprod,norm_one]

end ArcLength

/-- Local arclength normalization of an ordinary analytic straightening. -/
theorem arclength_straightening {D : Set ℂ} {p : ℂ} {v : ℂ → ℂ}
    (ho : IsOpen D) (hp : p ∈ frontier D) (hv : AnalyticAt ℂ v p)
    (hd : deriv v p ≠ 0) (hr : (v p).im = 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (v z).im = 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s p ∧
      (∀ᶠ z in 𝓝 p, z ∈ frontier D → (s z).im = 0 ∧ ‖deriv s z‖ = 1) ∧
      ∀ᶠ z in 𝓝 p, z ∈ D → (s z).im ≠ 0 := by
  let u := fun z => v z - v p
  have hu : AnalyticAt ℂ u p := hv.sub analyticAt_const
  have hn : deriv u p ≠ 0 := by
    rw [show deriv u p = deriv v p from
      (hv.differentiableAt.hasDerivAt.sub_const (v p)).deriv]
    exact hd
  obtain ⟨s,hs,ht⟩ := ArcLength.normalize hu hn (sub_self _)
  refine ⟨s,hs,?_,?_⟩
  · filter_upwards [ht,he] with z hz he' hf
    have h : (u z).im = 0 := by simp [u,he'.mp hf,hr]
    exact ⟨hz.1.mpr h,hz.2 h⟩
  · filter_upwards [ht,he] with z hz he' hf h
    have hh := hz.1.mp h
    have h' : z ∈ frontier D := he'.mpr (by simpa [u,he.self_of_nhds.mp hp] using hh)
    have hbad : z ∈ D ∩ frontier D := ⟨hf,h'⟩
    rw [ho.inter_frontier_eq] at hbad
    exact hbad

end Levi.ConePencil
