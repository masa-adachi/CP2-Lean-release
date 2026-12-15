import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transverse jets (Part IV, pp. 4–5 and Part VI, pp. 9–10)

There are two different issues. The Cauchy estimate after changing charts
gives a *conditional* recurrence for coefficient bounds. Its conclusion
gives convergence, but does not identify the series with the original
slope. The moving-center argument below proves the latter assertion for
a fixed leaf coordinate using finite derivatives and a mean value estimate.

The exact geometric inputs still required appear among the hypotheses.
-/

noncomputable section

open Filter Set
open scoped Topology NNReal ENNReal

namespace Levi.Jets

/-- Norm bound after multiplying the single-coefficient transition formula
by the radius to the power n. Here v is the Cauchy coefficient of the
truncated substitution, d is the slope derivative, A the change of
normal coordinate, and u the coefficient at the new center. -/
theorem transition_bound {v d A u : ℂ} {r c D L S : ℝ} {n : ℕ}
    (hr : 0 ≤ r) (hv : ‖v‖ * r ^ n ≤ c) (hd : ‖d‖ ≤ D)
    (hA : ‖A‖ ≤ L) (hu : ‖u‖ ≤ S) :
    ‖v + d * A ^ n * u‖ * r ^ n ≤ c + D * L ^ n * (S * r ^ n) := by
  have hpow := pow_le_pow_left₀ (norm_nonneg A) hA n
  have hdA := mul_le_mul hd hpow (by positivity) ((norm_nonneg _).trans hd)
  have hu' := mul_le_mul_of_nonneg_right hu (pow_nonneg hr n)
  calc
    _ ≤ (‖v‖ + ‖d * A ^ n * u‖) * r ^ n :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ ≤ _ := by
      rw [add_mul, norm_mul, norm_mul, norm_pow, mul_assoc (‖d‖ * ‖A‖ ^ n)]
      exact add_le_add hv (mul_le_mul hdA hu' (by positivity) (by
        exact le_trans (by positivity) hdA))

/-- In an estimate of the form x ≤ c + d*x, the term of degree n
is allowed to involve the unknown coefficient itself. -/
theorem absorb {x B c d : ℝ} (hx : 0 ≤ x)
    (h : x ≤ c + d * x) (hc : c ≤ B/2) (hd : d ≤ 1/2) : x ≤ B := by
  linarith [mul_le_mul_of_nonneg_right hd hx]

/-- Scaled form of the majorant argument. The parameter a is the
reciprocal of the Cauchy enlargement factor. Neither a growth estimate on
the finitely many initial coefficients nor a threshold index is required
as an input. The radius is selected *after* the threshold. -/
theorem exists_uniform_radius {S : ℕ → ℝ} {B R a L C D : ℝ}
    (hB : 0 < B) (hR : 0 < R) (ha : 0 ≤ a) (ha' : a < 1)
    (hL : 0 ≤ L) (hL' : L < 1) (hS : ∀ n, 0 ≤ S n) (h0 : S 0 ≤ B)
    (step : ∀ r : ℝ, 0 < r → r < R → ∀ n : ℕ, 0 < n →
      (∀ j < n, S j * r ^ j ≤ B) →
      S n * r ^ n ≤ C * a ^ n + D * L ^ n * (S n * r ^ n)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ n, S n * r ^ n ≤ B := by
  have hC : Tendsto (fun n : ℕ => C * a ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').const_mul C
  have hD : Tendsto (fun n : ℕ => D * L ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hL hL').const_mul D
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hC.eventually (gt_mem_nhds (half_pos hB))).and
      (hD.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range N, S j * r ^ j ≤ B := by
    rw [eventually_all_finset]
    intro j _
    by_cases hj : j = 0
    · exact Eventually.of_forall (fun _ => by simpa [hj] using h0)
    have hlim : Tendsto (fun r : ℝ => S j * r ^ j) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow hj, mul_zero] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).pow j).const_mul (S j)
    exact (hlim.eventually (gt_mem_nhds hB)).mono fun _ hx => le_of_lt hx
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < R :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR))
  obtain ⟨r, ⟨hr, hrR⟩, hi⟩ := (he.and hsmall).exists
  refine ⟨r, hr, hrR, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h0
    rcases lt_or_ge n N with hlt | hge
    · exact hi n (Finset.mem_range.2 hlt)
    obtain ⟨hc, hd⟩ := hN n hge
    exact absorb (mul_nonneg (hS n) (pow_nonneg hr.le n))
      (step r hr hrR n (Nat.pos_of_ne_zero hn) ih) (le_of_lt hc) (le_of_lt hd)

/-- A geometric coefficient bound yields an actual complex analytic function
on the open disk, together with the HasSum assertion there. -/
theorem analytic_series {g : ℕ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : ∀ n, ‖g n‖ * r ^ n ≤ B) :
    ∀ w : ℂ, ‖w‖ < r →
      AnalyticAt ℂ (fun z : ℂ => ∑' n, g n * z ^ n) w ∧
      HasSum (fun n => g n * w ^ n) (∑' n, g n * w ^ n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ g
  let ρ : ℝ≥0 := ⟨r, hr.le⟩
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound B
    intro n
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hg n
  intro w hw
  have hmem : w ∈ EMetric.ball (0 : ℂ) p.radius := by
    apply lt_of_lt_of_le _ hrad
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff (norm_nonneg w)]
    exact hw
  have hpos : 0 < p.radius := lt_of_le_of_lt (zero_le _) hmem
  have heq : p.sum = fun z : ℂ => ∑' n, g n * z ^ n :=
    FormalMultilinearSeries.ofScalarsSum_eq_tsum g
  constructor
  · rw [← heq]
    exact (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hmem
  · have hs := p.hasSum hmem
    rw [heq] at hs
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- The moving Taylor polynomial including degree n. -/
def movingPoly (f : ℝ → ℂ) (b : ℕ → ℝ → ℂ) (ζ : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), b j t * (ζ - f t) ^ j

/-- The derivative identity for normalized transverse coefficients. -/
def Transport (s : Set ℝ) (f v : ℝ → ℂ) (b : ℕ → ℝ → ℂ) : Prop :=
  ∀ t ∈ s, HasDerivAt f (v t) t ∧
    ∀ n : ℕ, HasDerivAt (b n) (((n+1 : ℕ) : ℂ) * v t * b (n+1) t) t

variable {s : Set ℝ} {f v : ℝ → ℂ} {b : ℕ → ℝ → ℂ}

/-- Exact finite telescoping. All terms except for the end term cancel,
so no exchange of derivatives and infinite sums is needed. -/
theorem Transport.derivative (h : Transport s f v b) {t : ℝ} (ht : t ∈ s)
    (ζ : ℂ) (n : ℕ) :
    HasDerivAt (movingPoly f b ζ n)
      (((n+1 : ℕ) : ℂ) * v t * b (n+1) t * (ζ - f t) ^ n) t := by
  obtain ⟨hf, hb⟩ := h t ht
  induction n with
  | zero =>
    have h0 : movingPoly f b ζ 0 = b 0 := by
      funext u
      simp [movingPoly]
    rw [h0]
    simpa using hb 0
  | succ n ih =>
    have hz : HasDerivAt (fun u => ζ - f u) (-v t) t := by
      simpa only [zero_sub] using (hasDerivAt_const t ζ).sub hf
    have hp : HasDerivAt (fun u => (ζ - f u) ^ (n+1))
        (((n+1 : ℕ) : ℂ) * (ζ - f t) ^ n * (-v t)) t := by
      exact (hasDerivAt_pow (n+1) (ζ - f t)).comp t hz
    have he :
        movingPoly f b ζ (n+1) = fun u =>
          movingPoly f b ζ n u + b (n+1) u * (ζ - f u) ^ (n+1) := by
      ext u : 1
      exact Finset.sum_range_succ _ _
    rw [he]
    convert ih.add ((hb (n+1)).mul hp) using 1
    ring

/-- Given a Cauchy bound on the coefficients, the moving Taylor
polynomials at two centers differ by a geometrically decreasing error. -/
theorem Transport.difference (h : Transport s f v b) (hs : Convex ℝ s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) {ζ : ℂ} {r q V C : ℝ}
    (hr : 0 < r) (hV : ∀ t ∈ s, ‖v t‖ ≤ V)
    (hb : ∀ t ∈ s, ∀ n, ‖b n t‖ * r ^ n ≤ C)
    (hd : ∀ t ∈ s, ‖ζ - f t‖ ≤ r * q) (n : ℕ) :
    ‖movingPoly f b ζ n y - movingPoly f b ζ n x‖ ≤
      (((n+1 : ℕ) : ℝ) * q ^ n * (V * C / r)) * ‖y - x‖ := by
  refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h.derivative ht ζ n).hasDerivWithinAt) ?_ hx hy
  intro t ht
  have hq : 0 ≤ q :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hd t ht)) hr
  have hV0 := (norm_nonneg _).trans (hV t ht)
  simp only [norm_mul, norm_pow, RCLike.norm_natCast]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ) * V * ‖b (n+1) t‖ * (r*q)^n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV t ht) (by positivity)) (norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) (hd t ht) n) (by positivity) (by positivity)
    _ = ((n+1 : ℕ) : ℝ) * q^n * (V * (‖b (n+1) t‖ * r^(n+1)) / r) := by
      rw [mul_pow, pow_succ, ← mul_assoc ‖b (n+1) t‖, ← mul_assoc V,
        mul_div_cancel_right₀ _ hr.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t ht (n+1)) hV0) hr.le)
      (by positivity)

/-- No flat discrepancy on a transversal. For any connected interval s,
uniformly controlled moving jets reconstruct the original slope at y
from the analytic series centered at x. -/
theorem Transport.identify (h : Transport s f v b) (hs : Convex ℝ s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) {r q V C : ℝ}
    (hr : 0 < r) (hq : 0 ≤ q) (hq' : q < 1) (hV : ∀ t ∈ s, ‖v t‖ ≤ V)
    (hb : ∀ t ∈ s, ∀ n, ‖b n t‖ * r ^ n ≤ C)
    (hd : ∀ t ∈ s, ‖f y - f t‖ ≤ r * q) :
    HasSum (fun j => b j x * (f y - f x) ^ j) (b 0 y) := by
  have hxy := (hd x hx).trans_lt (mul_lt_of_lt_one_right hr hq')
  have hsum := (analytic_series hr (hb x hx) _ hxy).2
  have hlim : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) * q^n) atTop (𝓝 0) := by
    have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq'
    simpa only [pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul, zero_add] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hqnorm).tendsto_atTop_zero.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'))
  have hg : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ) * q^n * (V * C / r)) * ‖y - x‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (hlim.mul_const (V * C / r)).mul_const ‖y-x‖
  have hpoly_y (n : ℕ) : movingPoly f b (f y) n y = b 0 y := by
    unfold movingPoly
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))]
    · simp
    · intro j _ hj
      rw [sub_self, zero_pow hj, mul_zero]
  have he : Tendsto (fun n => ‖movingPoly f b (f y) n x - b 0 y‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ hg
    intro n
    rw [norm_sub_rev, ← hpoly_y n]
    exact h.difference hs hx hy hr hV hb hd n
  have hu : Tendsto (movingPoly f b (f y) · x) atTop (𝓝 (b 0 y)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 he
  have hu' : Tendsto (movingPoly f b (f y) · x) atTop
      (𝓝 (∑' j, b j x * (f y - f x) ^ j)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rwa [tendsto_nhds_unique hu hu']

/-- On a sufficiently small real interval the genuine slope is the
restriction of a holomorphic function in the transverse coordinate.
The interval may cross its center in either direction. -/
theorem Transport.local_extension (h : Transport s f v b)
    {x : ℝ} (hx : s ∈ 𝓝 x) {r V C : ℝ}
    (hr : 0 < r) (hV : ∀ t ∈ s, ‖v t‖ ≤ V)
    (hb : ∀ t ∈ s, ∀ n, ‖b n t‖ * r ^ n ≤ C) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (f x) ∧ ∀ᶠ t in 𝓝 x, G (f t) = b 0 t := by
  let G := fun z : ℂ => ∑' j, b j x * (z - f x) ^ j
  have hx' := mem_of_mem_nhds hx
  refine ⟨G, ?_, ?_⟩
  · have hi : AnalyticAt ℂ (fun z : ℂ => z - f x) (f x) :=
      analyticAt_id.sub analyticAt_const
    exact (analytic_series hr (hb x hx') (f x - f x) (by simpa using hr)).1.comp (f := fun z => z - f x) hi
  have hf := (h x hx').1.continuousAt
  have hn : s ∩ f ⁻¹' Metric.ball (f x) (r/4) ∈ 𝓝 x :=
    inter_mem hx (hf.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨ε, hε, hi⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have h' : Transport (Metric.ball x ε) f v b := fun t ht => h t (hi ht).1
  have hd : ∀ t ∈ Metric.ball x ε, ‖f y - f t‖ ≤ r * (1/2) := by
    intro t ht
    have h1 : dist (f y) (f x) < r/4 := (hi hy).2
    have h2 : dist (f t) (f x) < r/4 := (hi ht).2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (f y) (f t) (f x)]
  exact (h'.identify (convex_ball x ε) (Metric.mem_ball_self hε) hy hr
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (fun t ht => hV t (hi ht).1) (fun t ht => hb t (hi ht).1) hd).tsum_eq

open Metric

/-- The coefficient estimate for the holomorphic truncated substitution,
using the actual Cauchy integral bound on the enlarged circle. -/
theorem scaled_cauchy {F : ℂ → ℂ} {c : ℕ → ℂ} {r a C : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hf : DiffContOnCl ℂ F (ball 0 (r/a)))
    (hc : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0)
    (hC : ∀ z ∈ sphere 0 (r/a), ‖F z‖ ≤ C) (n : ℕ) :
    ‖c n‖ * r^n ≤ C * a^n := by
  let R : ℝ≥0 := ⟨r/a, by positivity⟩
  have hR : 0 < R := div_pos hr ha
  have heq := hc.eq_formalMultilinearSeries (hf.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have hi : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (circleMap 0 (r/a) θ)‖) ≤ C * (2 * Real.pi) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (f := fun θ => ‖F (circleMap 0 (r/a) θ)‖) (C := C)
      (fun θ _ => by rw [norm_norm]; exact hC _ (circleMap_mem_sphere 0 (div_pos hr ha).le θ))
    rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at hb
    exact le_trans (le_abs_self _) hb
  have hC' := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_comm C, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at hC'
  rw [← FormalMultilinearSeries.ofScalars_norm ℂ c n, heq]
  refine (mul_le_mul_of_nonneg_right (norm_cauchyPowerSeries_le F 0 (r/a) n)
    (pow_nonneg hr.le n)).trans ?_
  rw [abs_of_pos (div_pos hr ha), mul_assoc, ← mul_pow, inv_div, div_mul_cancel₀ _ hr.ne']
  exact mul_le_mul_of_nonneg_right hC' (pow_nonneg ha.le n)

/-- Uniform convergence and analyticity from chart data, for one complex
leaf coordinate. The coefficients g i n are holomorphic on a leaf disk of
radius R. The bound S n is the actual supremum on the inner disk of radius
ρ across all charts. The input at the boundary is the transition formula
of Part IV, equation (6), together with the enlarged-disk control on
the holomorphic truncated substitution F under the inductive bound.
The Cauchy estimate and maximum principle are applied here in Lean. -/
theorem analytic_from_charts {ι : Type*} {g : ι → ℕ → ℂ → ℂ}
    {S : ℕ → ℝ} {ρ R B T a L C D : ℝ}
    (hR : 0 < R) (hρ : ρ ≤ R)
    (hB : 0 < B) (hT : 0 < T) (ha : 0 < a) (ha' : a < 1)
    (hL : 0 ≤ L) (hL' : L < 1) (hS : ∀ n, 0 ≤ S n) (h0 : S 0 ≤ B)
    (hhol : ∀ i n, DiffContOnCl ℂ (g i n) (ball 0 R))
    (hsup : ∀ n, IsLUB {x : ℝ | ∃ i, ∃ z ∈ closedBall (0 : ℂ) ρ, x = ‖g i n z‖} (S n))
    (hchart : ∀ r : ℝ, 0 < r → r < T → ∀ n : ℕ, 0 < n →
      (∀ j < n, S j * r ^ j ≤ B) → ∀ i, ∀ z ∈ sphere (0 : ℂ) R,
      ∃ (F : ℂ → ℂ) (c : ℕ → ℂ) (d A u : ℂ),
        DiffContOnCl ℂ F (ball 0 (r/a)) ∧
        HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 ∧
        (∀ w ∈ sphere 0 (r/a), ‖F w‖ ≤ C) ∧
        ‖d‖ ≤ D ∧ ‖A‖ ≤ L ∧ ‖u‖ ≤ S n ∧ g i n z = c n + d * A^n * u) :
    ∃ r : ℝ, 0 < r ∧ r < T ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) ρ,
      (∀ n, ‖g i n z‖ * r^n ≤ B) ∧
      ∀ w : ℂ, ‖w‖ < r →
        AnalyticAt ℂ (fun w : ℂ => ∑' n, g i n z * w^n) w ∧
        HasSum (fun n => g i n z * w^n) (∑' n, g i n z * w^n) := by
  have hstep : ∀ r : ℝ, 0 < r → r < T → ∀ n : ℕ, 0 < n →
      (∀ j < n, S j * r ^ j ≤ B) →
      S n * r ^ n ≤ C * a ^ n + D * L ^ n * (S n * r ^ n) := by
    intro r hr hrT n hn hj
    rw [← le_div_iff₀ (pow_pos hr n)]
    apply (hsup n).2
    rintro _ ⟨i, z, hz, rfl⟩
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hhol i n)
    · rw [frontier_ball _ hR.ne']
      intro y hy
      obtain ⟨F, c, d, A, u, hF, hc, hC, hd, hA, hu, he⟩ :=
        hchart r hr hrT n hn hj i y hy
      rw [he, le_div_iff₀ (pow_pos hr n)]
      exact transition_bound hr.le (scaled_cauchy hr ha hF hc hC n) hd hA hu
    · rw [closure_ball _ hR.ne']
      exact closedBall_subset_closedBall hρ hz
  obtain ⟨r, hr, hrT, hall⟩ := exists_uniform_radius hB hT ha.le ha' hL hL' hS h0 hstep
  refine ⟨r, hr, hrT, ?_⟩
  intro i z hz
  have hg : ∀ n, ‖g i n z‖ * r^n ≤ B := by
    intro n
    have hs : ‖g i n z‖ ≤ S n := (hsup n).1 ⟨i, z, hz, rfl⟩
    exact le_trans (mul_le_mul_of_nonneg_right hs (pow_nonneg hr.le n)) (hall n)
  exact ⟨hg, analytic_series (g := fun n => g i n z) hr hg⟩

end Levi.Jets

end
