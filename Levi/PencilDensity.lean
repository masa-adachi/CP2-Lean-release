import Levi.PencilReference
import Levi.PencilAngle
import Mathlib.Analysis.Analytic.Order

/-!
# Cone angle and completeness for the constructed fiber solution

The logarithmic trace gives a quantitative bound for the logarithmic
height derivative along a path. Integrating it proves divergence of the
length measured in the original plane, without changing coordinates.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex
open scoped Real

/-- The conformal density in the given fiber chart. -/
def fiberDensity (P : ℂ → ℂ) (H : ℂ → ℝ) (w : ℂ) := ‖P w‖ * Real.exp (H w)

namespace FiberSolution
variable {D : Set ℂ} {P s : ℂ → ℂ} {H : ℂ → ℝ} {p ξ : ℂ} {m : ℕ}

/-- Circumference divided by radial length at a zero of finite analytic order. -/
theorem angle (h : FiberSolution D P H) (ho : IsOpen D) (hp : p ∈ D)
    (ha : AnalyticAt ℂ P p) (hm : ha.order = m) (hξ : ‖ξ‖ = 1) :
    let ρ := fun z => fiberDensity P H (p + z)
    Tendsto (fun r : ℝ => metricLength ρ (circleMap 0 r) 0 (2*π) /
      metricLength ρ (fun t => t • ξ) 0 r) (𝓝[>] 0) (𝓝 (2*π*((m : ℝ)+1))) := by
  obtain ⟨f,hf,hn,he⟩ := ha.order_eq_nat_iff.mp hm
  have ht : Tendsto (fun z : ℂ => p + z) (𝓝 0) (𝓝 p) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun z : ℂ => p + z)).tendsto 0
  apply cone_angle (H := fun z => ‖f (p + z)‖ * Real.exp (H (p + z))) _ _ _ hξ
  · filter_upwards [ht.eventually hf.eventually_analyticAt,ht.eventually (ho.mem_nhds hp)]
      with z hz hw
    exact (hz.continuousAt.norm.mul (h.smooth _ hw).continuousAt.rexp).comp
      (continuousAt_const.add continuousAt_id)
  · simp only [add_zero]
    exact mul_pos (norm_pos_iff.mpr hn) (Real.exp_pos _)
  · filter_upwards [ht.eventually he] with z hz
    simp [fiberDensity,hz,smul_eq_mul,norm_pow,norm_mul,mul_assoc]

/-- The density is asymptotic to the pullback of the half-plane density. -/
theorem asymptotic (h : FiberSolution D P H) (ho : IsOpen D)
    (hp : p ∈ frontier D) (ha : ContinuousAt P p) (hn : P p ≠ 0)
    (hs : AnalyticAt ℂ s p) (hd : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0) :
    Tendsto (fun z => 2 * height (s z) * fiberDensity P H z / ‖deriv s z‖)
      (𝓝[D] p) (𝓝 1) := by
  have ht := (h.trace p hp s hs hd he).rexp
  rw [Real.exp_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (ha.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    (hs.deriv.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds]
      with z hz he' h₁ h₂
  have hy : 0 < height (s z) := abs_pos.mpr fun h =>
    (ho.frontier_eq ▸ he'.mpr h : z ∈ closure D \ D).2 hz
  rw [straightProfile,logHeight,Real.exp_sub,Real.exp_sub,Real.exp_sub,
    Real.exp_log (norm_pos_iff.mpr h₂),Real.exp_log (norm_pos_iff.mpr h₁),
    Real.exp_log (by positivity),fiberDensity]
  have hu := norm_ne_zero_iff.mpr h₁
  have hv := norm_ne_zero_iff.mpr h₂
  field_simp
  ring

variable {a b : ℝ} {γ : ℝ → ℂ}

/-- Every C¹ path tending to a boundary point has infinite length in the
metric. The path need not be transverse or monotone. -/
theorem complete (h : FiberSolution D P H) (ho : IsOpen D) (hs : StraightBoundary D)
    (hp : p ∈ frontier D) (ha : ∀ z ∈ closure D, ContinuousAt P z) (hn : P p ≠ 0)
    (hab : a < b) (hγ : ∀ t ∈ Ico a b, DifferentiableAt ℝ γ t)
    (hd : ContinuousOn (deriv γ) (Ico a b)) (hi : MapsTo γ (Ico a b) D)
    (ht : Tendsto γ (𝓝[<] b) (𝓝 p)) :
    Tendsto (fun t => metricLength (fiberDensity P H) γ a t) (𝓝[<] b) atTop := by
  obtain ⟨s,hs,hs',he⟩ := hs p hp
  have hev : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab)]
      with t ht hu using ⟨le_of_lt hu,ht⟩
  have hT := (h.asymptotic ho hp (ha _ (frontier_subset_closure hp)) hn hs hs' he).comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hev.mono fun _ h => hi h⟩)
  let y := fun t => (s (γ t)).im
  let Y := fun t => (deriv γ t * deriv s (γ t)).im
  let V := fun t => fiberDensity P H (γ t) * ‖deriv γ t‖
  have hV : ContinuousOn V (Ico a b) := by
    refine ContinuousOn.mul ?_ hd.norm
    intro t h'
    exact (((ha _ (subset_closure (hi h'))).norm.mul (h.smooth _ (hi h')).continuousAt.rexp).comp
      (hγ _ h').continuousAt).continuousWithinAt
  have htail : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b ∧ AnalyticAt ℂ s (γ t) ∧ y t ≠ 0 ∧
      ‖deriv s (γ t)‖ ≤ 4 * |y t| * fiberDensity P H (γ t) := by
    filter_upwards [hev,ht.eventually hs.eventually_analyticAt,ht.eventually he,
      ht.eventually (hs.deriv.continuousAt.eventually_ne hs'),
      hT.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with t ht hu hw h₁ h₂
    refine ⟨ht,hu,fun h => (ho.frontier_eq ▸ hw.mpr h : γ t ∈ closure D \ D).2 (hi ht),?_⟩
    have h₃ : 1/2 * ‖deriv s (γ t)‖ < 2 * |y t| * fiberDensity P H (γ t) :=
      (lt_div_iff₀ (norm_pos_iff.mpr h₁)).mp h₂
    linarith
  obtain ⟨c,hcb,hc'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp htail
  change c < b at hcb
  have hca := (hc' (left_mem_Ico.mpr hcb)).1.1
  have hy : Tendsto y (𝓝[<] b) (𝓝 0) := by
    have h₀ := continuous_im.continuousAt.tendsto.comp (hs.continuousAt.tendsto.comp ht)
    rwa [he.self_of_nhds.mp hp] at h₀
  have hlog := Real.tendsto_log_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy,htail.mono fun _ h => h.2.2.1⟩)
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hcb),
    hlog.eventually (eventually_le_atBot (Real.log (y c) - 4 *
      (M - metricLength (fiberDensity P H) γ a c)))] with t ht hu hlog'
  change c < t at hu
  have hsub : Icc c t ⊆ Ico c b := fun _ hw => ⟨hw.1,hw.2.trans_lt ht⟩
  have hI : Icc c t ⊆ Ico a b := fun _ hw => (hc' (hsub hw)).1
  have hd' (x) (hx : x ∈ Icc c t) : HasDerivAt y (Y x) x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x
      ((hc' (hsub hx)).2.1.differentiableAt.hasDerivAt.scomp x (hγ x (hI hx)).hasDerivAt)
  let G := fun x => -(Y x / y x)
  have hG : ContinuousOn G (Icc c t) := by
    have hw : ContinuousOn (fun x => deriv s (γ x)) (Icc c t) :=
      fun x hx => (((hc' (hsub hx)).2.1.deriv.continuousAt).comp
        (hγ _ (hI hx)).continuousAt).continuousWithinAt
    exact ((continuous_im.comp_continuousOn ((hd.mono hI).mul hw)).div
      (fun _ hx => (hd' _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hc' (hsub hx)).2.2.1)).neg
  have hInt := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hu.le hG
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.log (y x))
    (fun x hx => by rw [uIcc_of_le hu.le] at hx; exact ((hd' x hx).log
      (hc' (hsub hx)).2.2.1).neg) hInt
  have hineq : (∫ x in c..t, G x) ≤ 4 * metricLength (fiberDensity P H) γ c t := by
    unfold metricLength
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu.le hInt
      (ContinuousOn.intervalIntegrable_of_Icc hu.le (continuousOn_const.mul (hV.mono hI)))
    intro x hx
    have h₁ := (hc' (hsub hx)).2.2
    apply le_trans (neg_le_abs _)
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h₁.1)]
    have h₂ := abs_im_le_norm (deriv γ x * deriv s (γ x))
    rw [norm_mul] at h₂
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₁.2 (norm_nonneg _)).trans_eq ?_)
    ring
  have hsplit : metricLength (fiberDensity P H) γ a c + metricLength (fiberDensity P H) γ c t =
      metricLength (fiberDensity P H) γ a t := intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc hca (hV.mono fun _ h => ⟨h.1,h.2.trans_lt hcb⟩))
    (ContinuousOn.intervalIntegrable_of_Icc hu.le (hV.mono hI))
  change Real.log (y t) ≤ _ at hlog'
  rw [hft] at hineq
  change -Real.log (y t) - -Real.log (y c) ≤ 4 * metricLength (fiberDensity P H) γ c t at hineq
  linarith only [hineq,hsplit,hlog']

end FiberSolution
end Levi.ConePencil
