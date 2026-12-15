import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cone angles and boundary length in the fiber metric

At a zero of order m the density is |w|^m H(w), with H continuous and
positive at the origin. The angle in §2 is the limiting ratio between the
length of the coordinate circle and the length along any fixed radius.
Both lengths are computed from the conformal metric and actual curve speeds.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set Metric
open scoped Real

/-- Length of a parametrized curve in a conformal coordinate. -/
def metricLength (ρ : ℂ → ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ρ (γ t) * ‖deriv γ t‖

variable {ρ H : ℂ → ℝ} {m : ℕ} {ξ : ℂ}

/-- Extend a local continuous factor by clamping the radial variable.
The original values near zero are unchanged. -/
private theorem continuous_factor (h : ∀ᶠ z in 𝓝 0, ContinuousAt H z) :
    ∃ G : ℂ → ℝ, Continuous G ∧ H =ᶠ[𝓝 0] G := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  let f := fun z : ℂ => (r / max r ‖z‖) • z
  have hm (z : ℂ) : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  have hf : Continuous f :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun z => (hm z).ne')).smul continuous_id
  have hf' (z : ℂ) : f z ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff, show f z = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (hm z)), div_mul_eq_mul_div, div_le_iff₀ (hm z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  refine ⟨H ∘ f, continuous_iff_continuousAt.mpr
    (fun z => (show ContinuousAt H (f z) from hs (hf' z)).comp hf.continuousAt), ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz
  simp only [Function.comp_apply, f, one_smul, max_eq_left (mem_closedBall_zero_iff.mp hz), div_self hr.ne']

private theorem circle_length {r : ℝ} (hr : 0 < r)
    (he : ∀ z ∈ ball (0 : ℂ) (2*r), ρ z = ‖z‖^m * H z) :
    metricLength ρ (circleMap 0 r) 0 (2*π) =
      r^(m+1) * ∫ θ in (0 : ℝ)..(2*π), H (circleMap 0 r θ) := by
  rw [metricLength, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) (2*r) := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    linarith
  dsimp only
  rw [he _ hz, deriv_circleMap, norm_mul, Complex.norm_I, norm_circleMap_zero, abs_of_pos hr,
    pow_succ]
  ring

private theorem ray_length {r : ℝ} (hr : 0 < r) (hξ : ‖ξ‖ = 1)
    (he : ∀ z ∈ ball (0 : ℂ) (2*r), ρ z = ‖z‖^m * H z) :
    metricLength ρ (fun t => t • ξ) 0 r =
      r^(m+1) * ∫ s in (0 : ℝ)..1, s^m * H ((r*s) • ξ) := by
  let f : ℝ → ℝ := fun t => ρ (t • ξ) * ‖deriv (fun x : ℝ => x • ξ) t‖
  have he' := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := f) r
  rw [mul_zero,mul_one] at he'
  change (∫ t in (0 : ℝ)..r, f t) = _
  rw [← he', pow_succ', mul_assoc, ← intervalIntegral.integral_const_mul (r^m)]
  apply congrArg (r * ·)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hn : ‖(r*s) • ξ‖ = r*s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le hs.1), hξ, mul_one]
  have hz : (r*s) • ξ ∈ ball (0 : ℂ) (2*r) := by
    rw [mem_ball_zero_iff, hn]
    linarith only [hr, mul_le_of_le_one_right hr.le hs.2]
  have hd : deriv (fun x : ℝ => x • ξ) (r*s) = ξ := by
    simpa using ((hasDerivAt_id' (r*s)).smul_const ξ).deriv
  unfold f
  dsimp only
  rw [hd, hξ, mul_one, he _ hz, hn, mul_pow, mul_assoc]

/-- Cone angle of order m, for every radial direction. All assumptions
on the density are local. -/
theorem cone_angle (h : ∀ᶠ z in 𝓝 0, ContinuousAt H z) (h0 : 0 < H 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), ρ z = ‖z‖^m * H z) (hξ : ‖ξ‖ = 1) :
    Tendsto (fun r : ℝ => metricLength ρ (circleMap 0 r) 0 (2*π) /
      metricLength ρ (fun t => t • ξ) 0 r) (𝓝[>] 0) (𝓝 (2*π*((m : ℝ)+1))) := by
  obtain ⟨G,hG,hg⟩ := continuous_factor h
  have hg0 : 0 < G 0 := hg.self_of_nhds ▸ h0
  let C := fun r : ℝ => ∫ θ in (0 : ℝ)..(2*π), G (circleMap 0 r θ)
  let R := fun r : ℝ => ∫ s in (0 : ℝ)..1, s^m * G ((r*s) • ξ)
  have hc : Continuous C := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ => G (circleMap 0 r θ))
    simp only [Function.uncurry, circleMap_zero]
    fun_prop
  have hd : Continuous R := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r s => s^m * G ((r*s) • ξ))
    fun_prop
  have hc0 : C 0 = 2*π * G 0 := by simp [C]
  have hr0 : R 0 = G 0 / ((m : ℝ)+1) := by
    simp only [R, zero_mul, zero_smul, intervalIntegral.integral_mul_const, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    ring
  have hpos : 0 < R 0 := by rw [hr0]; positivity
  have ha := (hc.tendsto (0 : ℝ)).div (hd.tendsto (0 : ℝ)) hpos.ne'
  have ratio : C 0 / R 0 = 2*π*((m : ℝ)+1) := by
    rw [hc0,hr0]
    field_simp
    ring
  rw [ratio] at ha
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (he.and hg)
  refine (ha.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hε))] with r hr hr'
  have he' : ∀ z ∈ ball (0 : ℂ) (2*r), ρ z = ‖z‖^m * G z := by
    intro z hz
    obtain ⟨ha',hb'⟩ := hball ((mem_ball.mp hz).trans (by change r < ε/2 at hr'; linarith))
    exact ha'.trans (by rw [hb'])
  change 0 < r at hr
  rw [circle_length hr he', ray_length hr hξ he', mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  rfl

variable {a b c : ℝ} {γ : ℝ → ℂ}

/-- In an upper half-plane boundary coordinate, a density bounded below
by c/y bounds the length from below by the drop in c log y. No
monotonicity of the height along the curve is required. -/
theorem length_ge_log_drop (hab : a ≤ b) (hc : 0 ≤ c)
    (hγ : ∀ t ∈ Icc a b, DifferentiableAt ℝ γ t)
    (hd : ContinuousOn (deriv γ) (Icc a b)) (hρ : ContinuousOn (ρ ∘ γ) (Icc a b))
    (hy : ∀ t ∈ Icc a b, 0 < (γ t).im)
    (hl : ∀ t ∈ Icc a b, c / (γ t).im ≤ ρ (γ t)) :
    c * (Real.log (γ a).im - Real.log (γ b).im) ≤ metricLength ρ γ a b := by
  let F := fun t => -c * Real.log (γ t).im
  let G := fun t => -c * ((deriv γ t).im / (γ t).im)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (G t) t := by
    have him : HasDerivAt (fun s => (γ s).im) (deriv γ t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt
    exact (him.log (hy t ht).ne').const_mul _
  have hg : ContinuousOn G (Icc a b) := by
    have hγ' : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hd).div
      (Complex.continuous_im.comp_continuousOn hγ') (fun t ht => (hy t ht).ne'))
  have intG := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab hg
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le hab] at ht)) intG
  calc
    _ = F b - F a := by unfold F; ring
    _ = ∫ t in a..b, G t := hft.symm
    _ ≤ metricLength ρ γ a b := by
      apply intervalIntegral.integral_mono_on hab intG
        (ContinuousOn.intervalIntegrable_of_Icc hab (hρ.mul hd.norm))
      intro t ht
      have him := (neg_le_abs (deriv γ t).im).trans (Complex.abs_im_le_norm _)
      calc
        G t = c / (γ t).im * (-(deriv γ t).im) := by unfold G; ring
        _ ≤ c / (γ t).im * ‖deriv γ t‖ :=
          mul_le_mul_of_nonneg_left him (div_nonneg hc (hy t ht).le)
        _ ≤ ρ (γ t) * ‖deriv γ t‖ := mul_le_mul_of_nonneg_right (hl t ht) (norm_nonneg _)

/-- Every C¹ path in a boundary collar approaching height zero has infinite
length. The lower comparison holds, for instance, on the tail of a path
where 2y ρ tends to 1. -/
theorem boundary_complete (hab : a < b) (hc : 0 < c)
    (hγ : ∀ t ∈ Ico a b, DifferentiableAt ℝ γ t)
    (hd : ContinuousOn (deriv γ) (Ico a b)) (hρ : ContinuousOn (ρ ∘ γ) (Ico a b))
    (hy : ∀ t ∈ Ico a b, 0 < (γ t).im)
    (hl : ∀ t ∈ Ico a b, c / (γ t).im ≤ ρ (γ t))
    (h0 : Tendsto (fun t => (γ t).im) (𝓝[<] b) (𝓝 0)) :
    Tendsto (fun t => metricLength ρ γ a t) (𝓝[<] b) atTop := by
  have hh : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hab)] with t ht ht' using ⟨le_of_lt ht', ht⟩
  have hlog := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h0, hh.mono fun t ht => hy t ht⟩)
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [hh, hlog.eventually (eventually_le_atBot (Real.log (γ a).im - M / c))]
    with t ht ht'
  have hsub : Icc a t ⊆ Ico a b := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine le_trans ?_ (length_ge_log_drop ht.1 hc.le (fun s hs => hγ s (hsub hs))
    (hd.mono hsub) (hρ.mono hsub) (fun s hs => hy s (hsub hs)) (fun s hs => hl s (hsub hs)))
  rw [mul_comm, ← div_le_iff₀ hc]
  change Real.log (γ t).im ≤ _ at ht'
  linarith

/-- Completeness from the straight-boundary asymptotic of §2, with no
lower bound imposed on the initial part of the path. -/
theorem complete_of_boundary_asymptotic (hab : a < b)
    (hγ : ∀ t ∈ Ico a b, DifferentiableAt ℝ γ t)
    (hd : ContinuousOn (deriv γ) (Ico a b)) (hρ : ContinuousOn (ρ ∘ γ) (Ico a b))
    (hy : ∀ t ∈ Ico a b, 0 < (γ t).im)
    (h0 : Tendsto (fun t => (γ t).im) (𝓝[<] b) (𝓝 0))
    (h1 : Tendsto (fun t => 2 * (γ t).im * ρ (γ t)) (𝓝[<] b) (𝓝 1)) :
    Tendsto (fun t => metricLength ρ γ a t) (𝓝[<] b) atTop := by
  obtain ⟨s,hs,hs'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab) : Ioi a ∈ 𝓝[<] b)
      (h1.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))))
  change s < b at hs
  have hsub : Ico s b ⊆ Ico a b := fun t ht => ⟨le_of_lt (hs' ht).1, ht.2⟩
  have hL (t : ℝ) (ht : t ∈ Ico s b) : (1/4 : ℝ) / (γ t).im ≤ ρ (γ t) := by
    rw [div_le_iff₀ (hy t (hsub ht))]
    have he : (1:ℝ)/2 < 2 * (γ t).im * ρ (γ t) := (hs' ht).2
    linarith
  have htail := boundary_complete hs (by norm_num : (0:ℝ) < 1/4)
    (fun t ht => hγ t (hsub ht)) (hd.mono hsub) (hρ.mono hsub)
    (fun t ht => hy t (hsub ht)) hL h0
  have hleft : a ≤ s := (hsub (left_mem_Ico.mpr hs)).1
  have hint {t u : ℝ} (ht : a ≤ t) (hu : u < b) (htu : t ≤ u) :
      IntervalIntegrable (fun v => ρ (γ v) * ‖deriv γ v‖) MeasureTheory.volume t u :=
    ContinuousOn.intervalIntegrable_of_Icc htu ((hρ.mul hd.norm).mono
      (fun _ hv => ⟨ht.trans hv.1, hv.2.trans_lt hu⟩))
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs),
    htail.eventually (eventually_ge_atTop (M - metricLength ρ γ a s))] with t ht ht' hh
  have he : metricLength ρ γ a s + metricLength ρ γ s t = metricLength ρ γ a t :=
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hs hleft)
      (hint hleft ht (le_of_lt ht'))
  linarith

end Levi.ConePencil
