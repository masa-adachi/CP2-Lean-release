import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straightening the real transversal (Part IV, p. 6)

A chain of possibly different holomorphic maps between normalized first
integrals need not return to its initial chart. Under uniform contraction
and a uniform second order remainder estimate, the normalized compositions
converge uniformly on a smaller disk. The limiting analytic coordinate has
derivative one. A family of arcs satisfying a uniform quadratic contact
estimate is mapped to the real axis as a germ.

The existence of such a chain from positive curvature is a geometric input.
-/

noncomputable section
namespace Levi.Straighten

open Filter Set Metric
open scoped Topology

/-- Local data after selecting one contracting transition at each step.
The constant C in the Taylor estimate can be taken as a uniform bound
for the absolute remainder coefficient divided by the positive uniform
lower bound for the derivative norm. -/
structure Chain where
  R : ℝ
  q : ℝ
  C : ℝ
  φ : ℕ → ℂ → ℂ
  a : ℕ → ℝ
  radius : 0 < R
  nonneg : 0 ≤ q
  contract : q < 1
  C_nonneg : 0 ≤ C
  nonzero : ∀ n, a n ≠ 0
  hol : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 R)
  tangent : ∀ n, HasDerivAt (φ n) (a n : ℂ) 0
  small : ∀ n z, z ∈ ball (0 : ℂ) R → ‖φ n z‖ ≤ q * ‖z‖
  quadratic : ∀ n z, z ∈ ball (0 : ℂ) R →
    ‖φ n z - (a n : ℂ) * z‖ ≤ C * ‖(a n : ℂ)‖ * ‖z‖ ^ 2

namespace Chain

variable (c : Chain)

/-- Compositions along the chain. -/
def H : ℕ → ℂ → ℂ
  | 0 => id
  | n+1 => c.φ n ∘ H n

/-- Product of the real derivatives, with signs. -/
def A : ℕ → ℝ
  | 0 => 1
  | n+1 => c.a n * A n

/-- Normalized sequence. -/
def G (n : ℕ) (z : ℂ) := c.H n z / (c.A n : ℂ)

theorem A_ne_zero (n : ℕ) : (c.A n : ℂ) ≠ 0 := by
  induction n with
  | zero => simp [A]
  | succ n ih => simpa [A] using mul_ne_zero (Complex.ofReal_ne_zero.2 (c.nonzero n)) ih

theorem H_norm {z : ℂ} (hz : z ∈ ball (0 : ℂ) c.R) (n : ℕ) :
    ‖c.H n z‖ ≤ c.q ^ n * ‖z‖ := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have hq := pow_le_one₀ c.nonneg c.contract.le (n := n)
    have hmem : c.H n z ∈ ball (0 : ℂ) c.R := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      exact (ih.trans (mul_le_of_le_one_left (norm_nonneg _) hq)).trans_lt hz
    rw [H, Function.comp_apply, pow_succ', mul_assoc]
    exact (c.small n _ hmem).trans (mul_le_mul_of_nonneg_left ih c.nonneg)

theorem H_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) c.R) (n : ℕ) :
    c.H n z ∈ ball (0 : ℂ) c.R := by
  have h := c.H_norm hz n
  rw [mem_ball, dist_zero_right] at hz ⊢
  exact (h.trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ c.nonneg c.contract.le))).trans_lt hz

@[simp] theorem H_zero (n : ℕ) : c.H n 0 = 0 := by
  simpa using c.H_norm (mem_ball_self c.radius) n

theorem H_hol (n : ℕ) : DifferentiableOn ℂ (c.H n) (ball 0 c.R) := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih => exact (c.hol n).comp ih fun _ hz => c.H_mem hz n

theorem H_deriv (n : ℕ) : HasDerivAt (c.H n) (c.A n : ℂ) 0 := by
  induction n with
  | zero => simpa [H, A] using (hasDerivAt_id (0 : ℂ))
  | succ n ih =>
    have hφ : HasDerivAt (c.φ n) (c.a n : ℂ) (c.H n 0) := by
      rw [H_zero]
      exact c.tangent n
    simpa only [H, A, Complex.ofReal_mul] using hφ.comp 0 ih

theorem G_deriv (n : ℕ) : HasDerivAt (c.G n) 1 0 := by
  simpa only [div_self (c.A_ne_zero n)] using (c.H_deriv n).div_const (c.A n : ℂ)

/-- A relative increment bound. It works for both signs of the real
multipliers, and requires no division by the value of a composition. -/
theorem increment {z : ℂ} (hz : z ∈ ball (0 : ℂ) c.R) (n : ℕ) :
    ‖c.G (n+1) z - c.G n z‖ ≤ c.C * ‖c.H n z‖ * ‖c.G n z‖ := by
  have hne := Complex.ofReal_ne_zero.2 (c.nonzero n)
  have hpos := norm_pos_iff.2 hne
  have he : c.G (n+1) z - c.G n z =
      (c.φ n (c.H n z) - (c.a n : ℂ) * c.H n z) /
        ((c.a n : ℂ) * (c.A n : ℂ)) := by
    rw [G, G, H, Function.comp_apply, A, Complex.ofReal_mul, sub_div,
      mul_div_mul_left _ _ hne]
  rw [he, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (c.quadratic n _ (c.H_mem hz n))
    (by positivity)).trans_eq ?_
  rw [G, norm_div, div_mul_eq_div_div, mul_right_comm c.C, mul_div_cancel_right₀ _ hpos.ne']
  ring

/-- The secondary disk can be chosen uniformly over the whole chain. -/
theorem choose_radius : ∃ r : ℝ, 0 < r ∧ r ≤ c.R ∧ 2 * c.C * r ≤ 1 - c.q := by
  have h0 := c.C_nonneg
  have h1 := sub_pos.2 c.contract
  let r := min c.R ((1 - c.q) / (2 * c.C + 1))
  have hr : 0 < r := lt_min c.radius (by positivity)
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  calc
    _ ≤ r * (2 * c.C + 1) := by linarith
    _ ≤ 1 - c.q := (le_div_iff₀ (by positivity : 0 < 2 * c.C + 1)).1 (min_le_right _ _)

variable {r : ℝ}

/-- If the current normalized map is bounded by 2r, its increment is
bounded by a summable geometric majorant. -/
theorem step {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hrR : r ≤ c.R)
    (hsmall : 2 * c.C * r ≤ 1 - c.q) (n : ℕ) (hn : ‖c.G n z‖ ≤ 2*r) :
    ‖c.G (n+1) z - c.G n z‖ ≤ (1 - c.q) * r * c.q^n := by
  have hzR := ball_subset_ball hrR hz
  have hzr : ‖z‖ < r := by simpa [mem_ball] using hz
  have hr := (norm_nonneg _).trans hzr.le
  have hq := c.nonneg
  have hC := c.C_nonneg
  have hH := (c.H_norm hzR n).trans
    (mul_le_mul_of_nonneg_left hzr.le (pow_nonneg hq n))
  calc
    _ ≤ _ := c.increment hzR n
    _ ≤ c.C * (c.q ^ n * r) * (2*r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH hC) hn (norm_nonneg _) (by positivity)
    _ = (2 * c.C * r) * r * c.q^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall hr) (pow_nonneg hq n)

/-- Closing the induction with r(2 - qⁿ) avoids an infinite product. -/
theorem G_bound {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hrR : r ≤ c.R)
    (hsmall : 2 * c.C * r ≤ 1 - c.q) (n : ℕ) : ‖c.G n z‖ ≤ 2*r := by
  have hzr : ‖z‖ < r := by simpa [mem_ball] using hz
  have hr := (norm_nonneg _).trans hzr.le
  have hq := c.nonneg
  have hp (k : ℕ) : r * (2 - c.q^k) ≤ 2*r := by
    linarith [mul_nonneg hr (pow_nonneg hq k)]
  suffices ‖c.G n z‖ ≤ r * (2 - c.q^n) from this.trans (hp n)
  induction n with
  | zero => simpa [G, H, A, show (2 : ℝ) - 1 = 1 by norm_num] using hzr.le
  | succ n ih =>
    calc
      _ ≤ ‖c.G (n+1) z - c.G n z‖ + ‖c.G n z‖ := by
        simpa using norm_add_le (c.G (n+1) z - c.G n z) (c.G n z)
      _ ≤ _ := add_le_add (c.step hz hrR hsmall n (ih.trans (hp n))) ih
      _ = _ := by ring

/-- Uniform convergence of the holomorphic normalized compositions. -/
theorem convergence (hrR : r ≤ c.R) (hsmall : 2 * c.C * r ≤ 1 - c.q) :
    ∃ F : ℂ → ℂ, TendstoUniformlyOn c.G F atTop (ball 0 r) := by
  let d := fun n z => c.G (n+1) z - c.G n z
  have hu := (summable_geometric_of_lt_one c.nonneg c.contract).mul_left ((1 - c.q) * r)
  have ht := tendstoUniformlyOn_tsum_nat (f := d) (s := ball 0 r) hu
    (fun n _ hz => c.step hz hrR hsmall n (c.G_bound hz hrR hsmall n))
  refine ⟨fun z => (∑' n, d n z) + c.G 0 z, Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 ht ε hε] with n hn z hz
  have h := hn z hz
  change dist (∑' j, d j z) (∑ j ∈ Finset.range n, (c.G (j+1) z - c.G j z)) < ε at h
  rw [Finset.sum_range_sub (fun j => c.G j z), dist_eq_norm] at h
  rw [dist_eq_norm]
  convert h using 2
  ring

/-- Weierstrass convergence, including the derivative at the origin. -/
theorem analytic_limit {F : ℂ → ℂ} (hr : 0 < r) (hrR : r ≤ c.R)
    (ht : TendstoUniformlyOn c.G F atTop (ball 0 r)) :
    AnalyticOnNhd ℂ F (ball 0 r) ∧ F 0 = 0 ∧ HasDerivAt F 1 0 := by
  have hhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (c.G n) (ball 0 r) :=
    Eventually.of_forall fun n => ((c.H_hol n).mono (ball_subset_ball hrR)).div_const _
  have hu := ht.tendstoLocallyUniformlyOn
  have hf := hu.differentiableOn hhol isOpen_ball
  have hz : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  refine ⟨hf.analyticOnNhd isOpen_ball, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht.tendsto_at hz)
    simp [G]
  · have hd := (hu.deriv hhol isOpen_ball).tendsto_at hz
    have heq : deriv F 0 = 1 := by
      apply tendsto_nhds_unique hd
      simpa only [Function.comp_apply, (c.G_deriv _).deriv] using
        (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop (α := ℕ)))
    rw [← heq]
    exact (hf.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt

/-- Quadratic contact improves to zero imaginary part in the limit.
Only the real character of the normalizing products is used here. -/
theorem real_limit {F : ℂ → ℂ} (hrR : r ≤ c.R)
    (ht : TendstoUniformlyOn c.G F atTop (ball 0 r))
    {z : ℂ} (hz : z ∈ ball 0 r) {K : ℝ}
    (hquad : ∀ n, |(c.H n z).im| ≤ K * ‖c.H n z‖^2) : (F z).im = 0 := by
  have hg := ht.tendsto_at hz
  have hh : Tendsto (fun n => ‖c.H n z‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (c.H_norm (ball_subset_ball hrR hz))
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one c.nonneg c.contract).mul_const ‖z‖
  have hlim : Tendsto (fun n => K * ‖c.H n z‖ * ‖c.G n z‖) atTop (𝓝 0) := by
    simpa using (hh.const_mul K).mul hg.norm
  have h0 : Tendsto (fun n => |(c.G n z).im|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) _ hlim
    intro n
    rw [G, Complex.div_ofReal_im, abs_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_right (hquad n) (abs_nonneg _)).trans_eq ?_
    ring
  exact abs_eq_zero.mp (tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hg
    |>.abs) h0)

/-- Equality of germs. The initial arc has a regular normalized real
parametrization. A real inverse function theorem gives the missing
inclusion of an interval in the image. -/
theorem equality_of_germs {F : ℂ → ℂ} {Γ : Set ℂ}
    (hF : AnalyticAt ℂ F 0) (hF' : HasDerivAt F 1 0)
    {g : ℝ → ℂ} (hg : HasStrictDerivAt g 1 0) (hg0 : g 0 = 0)
    (hΓ : ∀ᶠ t in 𝓝 0, g t ∈ Γ)
    (hin : ∀ᶠ z in 𝓝 0, z ∈ Γ → (F z).im = 0) :
    ∀ᶠ z in 𝓝 0, z ∈ Γ ↔ (F z).im = 0 := by
  obtain ⟨p, hp⟩ := hF
  have hstrict : HasStrictDerivAt F 1 0 := by
    rw [← hF'.deriv, hp.deriv]
    exact hp.hasStrictDerivAt
  have hder := hstrict.hasStrictFDerivAt_equiv one_ne_zero
  let e := hder.toPartialHomeomorph F
  have hu : e.source ∈ 𝓝 0 := e.open_source.mem_nhds hder.mem_toPartialHomeomorph_source
  let u := fun t => (F (g t)).re
  have hh : HasStrictDerivAt u 1 0 := by
    have hd := hstrict.comp_of_eq 0 hg hg0.symm
    have hre : HasStrictFDerivAt Complex.re Complex.reCLM (F (g 0)) :=
      Complex.reCLM.hasStrictFDerivAt
    simpa [u, Function.comp_def] using hre.comp_hasStrictDerivAt 0 hd
  have hmap : map u (𝓝 0) = 𝓝 (F 0).re := by
    simpa [u, hg0] using hh.map_nhds_eq one_ne_zero
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  have hw : u '' {t | g t ∈ Γ ∧ g t ∈ e.source ∧ (F (g t)).im = 0} ∈ 𝓝 (F 0).re := by
    rw [← hmap]
    apply image_mem_map
    filter_upwards [hΓ, hgt hu, hgt.eventually hin] with t ht ht' ht'' using ⟨ht, ht', ht'' ht⟩
  have hre : Tendsto (fun z => (F z).re) (𝓝 0) (𝓝 (F 0).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hF'.continuousAt.tendsto
  filter_upwards [hin, hu, hre hw] with z hz hz' hz''
  refine ⟨hz, fun h => ?_⟩
  obtain ⟨t, ⟨ht, ht', ht''⟩, htz⟩ := hz''
  have hEq : e (g t) = e z := Complex.ext htz (ht''.trans h.symm)
  exact e.injOn ht' hz' hEq ▸ ht

/-- A holomorphic coordinate straightening the first arc in the sequence.
The input is simultaneous uniform quadratic contact and forward invariance
in a common disk. No analyticity of any of the arcs is assumed. -/
theorem straighten {Γ : ℕ → Set ℂ} {K : ℝ}
    (hinv : ∀ n z, z ∈ ball 0 c.R → z ∈ Γ n → c.φ n z ∈ Γ (n+1))
    (hcontact : ∀ n z, z ∈ ball 0 c.R → z ∈ Γ n → |z.im| ≤ K * ‖z‖^2)
    {g : ℝ → ℂ} (hg : HasStrictDerivAt g 1 0) (hg0 : g 0 = 0)
    (hΓ : ∀ᶠ t in 𝓝 0, g t ∈ Γ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧ HasDerivAt F 1 0 ∧
      ∀ᶠ z in 𝓝 0, z ∈ Γ 0 ↔ (F z).im = 0 := by
  obtain ⟨r, hr, hrR, hsmall⟩ := c.choose_radius
  obtain ⟨F, ht⟩ := c.convergence hrR hsmall
  obtain ⟨hF, hF0, hF'⟩ := c.analytic_limit hr hrR ht
  have hfa := hF _ (mem_ball_self hr)
  refine ⟨F, hfa, hF0, hF', equality_of_germs hfa hF' hg hg0 hΓ ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  intro h
  have hmem := c.H_mem (ball_subset_ball hrR hz)
  apply c.real_limit hrR ht hz (K := K)
  intro n
  apply hcontact n _ (hmem n)
  induction n with
  | zero => exact h
  | succ n ih => exact hinv n _ (hmem n) ih

end Chain
end Levi.Straighten
end
