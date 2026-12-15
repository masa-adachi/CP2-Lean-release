import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Part V, pp. 3–8. Transverse estimates on the complement of a closed set

The independent variable can range over a transverse disk or over a flow box.
The functions appearing under integrals are real. In particular a field called
`grad` denotes a *length* (e.g. the length of the gradient), not a differential
operator implicitly assumed to enjoy calculus rules.

The geometric comparison and weak integral identities are explicit inputs.
The small relative errors, coercivity, uniform integral estimates and passage to
the limit are proved here. No regularity of the deleted set is used.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace Levi.Transverse

section Localization

variable {X : Type*} {l : Filter X}

/-- Part V, p. 3. Localize the Poincaré density. The inputs are monotonicity
and the comparison from the restricted covering disks of radii `s < 1`. -/
theorem localization {a b : X → ℝ}
    (ha : ∀ᶠ x in l, 0 < a x) (hmono : ∀ᶠ x in l, a x ≤ b x)
    (hcover : ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ x in l, b x ≤ a x / s) :
    Tendsto (fun x => b x / a x) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    filter_upwards [ha, hmono] with x hx h
    exact hr.trans_le ((one_le_div hx).2 h)
  · intro r hr
    let t := (r + 1) / 2
    have ht : 1 < t := by dsimp [t]; linarith
    have hp : 0 < t := zero_lt_one.trans ht
    filter_upwards [ha, hcover t⁻¹ (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ ht)] with x hx h
    rw [div_inv_eq_mul, mul_comm] at h
    exact ((div_le_iff₀ hx).2 h).trans_lt (by dsimp [t]; linarith)

/-- Part V, p. 4. On a common restriction `d`, the two original densities
`a` and `b` agree up to a factor tending to one, even on varying components.
Here `b` already includes the conformal change of coordinates. -/
theorem overlap_log {a b d : X → ℝ}
    (ha : ∀ᶠ x in l, 0 < a x) (hb : ∀ᶠ x in l, 0 < b x)
    (hma : ∀ᶠ x in l, a x ≤ d x) (hmb : ∀ᶠ x in l, b x ≤ d x)
    (hca : ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ x in l, d x ≤ a x / s)
    (hcb : ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ x in l, d x ≤ b x / s) :
    Tendsto (fun x => Real.log (b x / a x)) l (𝓝 0) := by
  have h := ((localization ha hma hca).div (localization hb hmb hcb) one_ne_zero).log
    (by simp)
  rw [div_one, Real.log_one] at h
  apply h.congr'
  filter_upwards [ha, hb, hma] with x hx hy hd
  have hp := hx.trans_le hd
  congr 1
  field_simp; ring

private theorem weighted_zero {w u : X → ℝ} (hw : ∀ x, |w x| ≤ 1)
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun x => w x * u x) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun x => -|u x|) (h := fun x => |u x|) ?_ ?_ ?_ ?_
  · simpa using hu.abs.neg
  · simpa using hu.abs
  · intro x
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw x)
  · intro x
    apply le_of_abs_le
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw x)

/-- Equations (5)–(6). The numerator is `Q₀ / (a λ²)` after using the
partition-of-unity identity and the local equations. The remainder `r` consists
of cutoff derivative terms divided by `a λ²`. No limits of the weights needed. -/
theorem glued_ratio {ι : Type*} [Fintype ι] {w u : ι → X → ℝ} {r : X → ℝ}
    (hw : ∀ i x, |w i x| ≤ 1) (hu : ∀ i, Tendsto (u i) l (𝓝 0))
    (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun x =>
      (1 + (∑ i, w i x * (Real.exp (2 * u i x) - 1)) + r x) /
      Real.exp (2 * ∑ i, w i x * u i x)) l (𝓝 1) := by
  have hv : Tendsto (fun x => ∑ i, w i x * u i x) l (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset ι)
      (fun i _ => weighted_zero (hw i) (hu i))
    simpa using h
  have he : ∀ i, Tendsto (fun x => Real.exp (2 * u i x) - 1) l (𝓝 0) := by
    intro i
    simpa using (((hu i).const_mul 2).rexp.sub (tendsto_const_nhds (x := (1 : ℝ))))
  have hw' : Tendsto (fun x => ∑ i, w i x * (Real.exp (2 * u i x) - 1)) l (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset ι)
      (fun i _ => weighted_zero (hw i) (he i))
    simpa using h
  have hden := (hv.const_mul 2).rexp
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add hw').add hr
  simpa using hnum.div hden (Real.exp_pos _).ne'

end Localization

section Reaction

/-- The nonlinear term in (7), (9), and (10). -/
def reaction (u : ℝ) : ℝ := Real.exp (2 * u) - 1

/-- Half the lower derivative bound on `[-C,C]`. -/
def kappa (C : ℝ) : ℝ := Real.exp (-(2 * C))

theorem kappa_pos (C : ℝ) : 0 < kappa C := Real.exp_pos _

theorem kappa_le_one {C : ℝ} (hc : 0 ≤ C) : kappa C ≤ 1 := by
  unfold kappa
  exact Real.exp_le_one_iff.mpr (by linarith)

private theorem tangent (x y : ℝ) :
    2 * Real.exp (2 * x) * (y - x) ≤ reaction y - reaction x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * y - 2 * x))
    (Real.exp_pos (2 * x)).le
  rw [← Real.exp_add, add_sub_cancel] at h
  unfold reaction
  linarith

/-- Uniform secant bounds, including coincident endpoints. The proof uses
tangent inequalities at both endpoints and does not assume a derivative bound. -/
theorem secant_bounds {C x y : ℝ} (hx : -C ≤ x) (hy : y ≤ C) (hxy : x ≤ y) :
    2 * kappa C * (y - x) ≤ reaction y - reaction x ∧
    reaction y - reaction x ≤ 2 * Real.exp (2 * C) * (y - x) := by
  have hlo : kappa C ≤ Real.exp (2 * x) :=
    Real.exp_le_exp.mpr (by linarith)
  have hhi : Real.exp (2 * y) ≤ Real.exp (2 * C) :=
    Real.exp_le_exp.mpr (by linarith)
  constructor
  · refine le_trans ?_ (tangent x y)
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy)
  · refine le_trans (b := 2 * Real.exp (2 * y) * (y - x)) ?_
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy))
    linarith [tangent y x]

/-- A coefficient for the difference equation (10), obtained without
dividing by a possibly vanishing difference. -/
theorem linearization {C x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    ∃ c, 2 * kappa C ≤ c ∧ c ≤ 2 * Real.exp (2 * C) ∧
      reaction y - reaction x = c * (y - x) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans hx
  rcases abs_le.mp hx with ⟨hx₁, hx₂⟩
  rcases abs_le.mp hy with ⟨hy₁, hy₂⟩
  rcases lt_trichotomy x y with h | h | h
  · have hb := secant_bounds hx₁ hy₂ h.le
    exact ⟨(reaction y - reaction x) / (y - x),
      (le_div_iff₀ (sub_pos.mpr h)).mpr hb.1, (div_le_iff₀ (sub_pos.mpr h)).mpr hb.2,
      (div_mul_cancel₀ _ (sub_pos.mpr h).ne').symm⟩
  · refine ⟨2 * kappa C, le_rfl, ?_, by simp [h]⟩
    have hk : kappa C ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · have hb := secant_bounds hy₁ hx₂ h.le
    refine ⟨(reaction x - reaction y) / (x - y),
      (le_div_iff₀ (sub_pos.mpr h)).mpr hb.1, (div_le_iff₀ (sub_pos.mpr h)).mpr hb.2, ?_⟩
    rw [← neg_sub x y, mul_neg, div_mul_cancel₀ _ (sub_pos.mpr h).ne', neg_sub]

theorem reaction_coercivity {C u : ℝ} (hu : |u| ≤ C) :
    2 * kappa C * u ^ 2 ≤ reaction u * u := by
  have h0 : |(0 : ℝ)| ≤ C := by simpa using (abs_nonneg _).trans hu
  obtain ⟨c, hl, _, h⟩ := linearization h0 hu
  have hz : reaction 0 = 0 := by simp [reaction]
  rw [hz, sub_zero, sub_zero] at h
  rw [h, mul_assoc c, ← sq]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

private theorem young (a b : ℝ) {k : ℝ} (hk : 0 < k) :
    a * b ≤ k * b ^ 2 + a ^ 2 / (4 * k) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (a - 2 * k * b)]

end Reaction

section Energy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Fatou's lemma in a form that keeps all approximating estimates as real
Bochner integrals. Every approximant must actually be integrable. -/
theorem finite_energy_of_limit {d : ℕ → X → ℝ} {e : X → ℝ} {B : ℝ}
    (hd : ∀ n, Integrable (d n) μ) (hnn : ∀ n x, 0 ≤ d n x)
    (hb : ∀ n, ∫ x, d n x ∂μ ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (e x))) :
    Integrable e μ := by
  have he : 0 ≤ᵐ[μ] e := by
    filter_upwards [ht] with x hx
    exact ge_of_tendsto hx (Eventually.of_forall fun n => hnn n x)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hd n).1) ht, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal he]
  let f : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (d n x)
  have hme : ∀ n, AEMeasurable (f n) μ := fun n =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hd n).aemeasurable
  have hlim : (fun x => ENNReal.ofReal (e x)) =ᵐ[μ]
      (fun x => liminf (fun n => f n x) atTop) := by
    filter_upwards [ht] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine lt_of_le_of_lt ((lintegral_liminf_le' hme).trans ?_) (ENNReal.ofReal_lt_top (r := B))
  apply liminf_le_of_frequently_le'
  apply Frequently.of_forall
  intro n
  exact (ofReal_integral_eq_lintegral_ofReal (hd n)
    (Eventually.of_forall fun x => hnn n x)).symm.trans_le (ENNReal.ofReal_le_ofReal (hb n))

/-- A weak test with nonpositive integral and a uniformly bounded error
gives finite energy in the limit. Used below for (4), (8), and (10). -/
theorem finite_energy_of_test {d test err : ℕ → X → ℝ} {e : X → ℝ} {k B : ℝ}
    (hk : 0 < k) (hd : ∀ n, Integrable (d n) μ) (hnn : ∀ n x, 0 ≤ d n x)
    (htest : ∀ n, Integrable (test n) μ) (herr : ∀ n, Integrable (err n) μ)
    (hweak : ∀ n, ∫ x, test n x ∂μ ≤ 0) (hb : ∀ n, ∫ x, err n x ∂μ ≤ B)
    (hdom : ∀ n x, k * d n x ≤ test n x + err n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (e x))) :
    Integrable e μ := by
  apply finite_energy_of_limit (B := B / k) hd hnn _ ht
  intro n
  have h := integral_mono ((hd n).const_mul k) ((htest n).add (herr n)) (hdom n)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (htest n) (herr n)] at h
  rw [le_div_iff₀ hk, mul_comm]
  exact h.trans (by linarith only [hweak n, hb n])

/-- Local energy density. `g` is a derivative length, `m` a weight. -/
def energy (g m u : ℝ) : ℝ := g ^ 2 + (m * u) ^ 2

theorem energy_nonneg (g m u : ℝ) : 0 ≤ energy g m u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Pointwise expression after testing (7) by the solution itself.
`E` is the unsmoothed potential weight `E₀`; `f = Q₀ - E₀`. -/
def scalarTest (g E u f : ℝ) : ℝ := g ^ 2 + E * reaction u * u - f * u

/-- Weighted Young inequality applied *before* integrating. -/
theorem scalar_absorption {C g m E u f : ℝ}
    (hc : 0 ≤ C) (hE : 0 ≤ E) (hm : m ^ 2 = 1 + E) (hu : |u| ≤ C) :
    kappa C * energy g m u ≤
      scalarTest g E u f + (2 * kappa C * C ^ 2 + (f / m) ^ 2 / (4 * kappa C)) := by
  have hm' : m ≠ 0 := by
    intro h
    rw [h] at hm
    linarith
  have hk := kappa_pos C
  have hforce := young (f / m) (m * u) hk
  rw [← mul_assoc, div_mul_cancel₀ _ hm', mul_pow m, hm] at hforce
  have hg := mul_le_mul_of_nonneg_right (kappa_le_one hc) (sq_nonneg g)
  have hreact := mul_le_mul_of_nonneg_left (reaction_coercivity hu) hE
  have hsq : u ^ 2 ≤ C ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hb := mul_le_mul_of_nonneg_left hsq hk.le
  unfold energy scalarTest
  rw [mul_pow m, hm]
  linarith only [hforce, hg, hreact, hb]

/-- Part V, p. 7. If the weak tests hold on an exhaustion, a bounded sequence
with an a.e. interior limit has finite weighted energy. The fields are extended
by zero outside the exhaustion domains. No bound on the unweighted `f` is used.
Existence of solutions and the interior convergent subsequence are inputs. -/
theorem exhaustion_energy [IsFiniteMeasure μ]
    {C : ℝ} {E m f u g : X → ℝ} {uₙ gₙ : ℕ → X → ℝ}
    (hc : 0 ≤ C) (hE : ∀ x, 0 ≤ E x) (hm : ∀ x, m x ^ 2 = 1 + E x)
    (hf : Integrable (fun x => (f x / m x) ^ 2) μ)
    (hu : ∀ n x, |uₙ n x| ≤ C)
    (hd : ∀ n, Integrable (fun x => energy (gₙ n x) (m x) (uₙ n x)) μ)
    (htest : ∀ n, Integrable (fun x => scalarTest (gₙ n x) (E x) (uₙ n x) (f x)) μ)
    (hweak : ∀ n, ∫ x, scalarTest (gₙ n x) (E x) (uₙ n x) (f x) ∂μ ≤ 0)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => uₙ n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => gₙ n x) atTop (𝓝 (g x))) :
    Integrable (fun x => energy (g x) (m x) (u x)) μ := by
  let r : X → ℝ := fun x =>
    2 * kappa C * C ^ 2 + (f x / m x) ^ 2 / (4 * kappa C)
  have hr : Integrable r μ :=
    (integrable_const _).add (hf.div_const _)
  refine finite_energy_of_test (err := fun _ => r) (B := ∫ x, r x ∂μ)
    (kappa_pos C) hd (fun _ _ => energy_nonneg _ _ _) htest (fun _ => hr) hweak
    (fun _ => le_rfl) (fun n x => scalar_absorption hc (hE x) (hm x) (hu n x)) ?_
  filter_upwards [ht] with x hx
  exact (hx.2.pow 2).add ((hx.1.const_mul (m x)).pow 2)

end Energy

section Overlap

/-- Both one-sided truncations can be combined after taking absolute values. -/
def truncation (h ε : ℝ) : ℝ := max (|h| - ε) 0

/-- The derivative magnitude on the active part of the truncation. -/
def active (h ε g : ℝ) : ℝ := if ε < |h| then g else 0

def overlapEnergy (h ε g χ ρ : ℝ) : ℝ :=
  energy (χ * active h ε g) (χ * ρ) (truncation h ε)

/-- The sum of the two weak tests on p. 4, after bounding the mixed
derivative term by absolute values. `b` is the norm of the cutoff derivative. -/
def overlapTest (h ε g χ ρ b : ℝ) : ℝ :=
  (χ * active h ε g) ^ 2 + (χ * ρ) ^ 2 * |reaction h| * truncation h ε -
    2 * |χ * active h ε g| * (|b| * truncation h ε)

theorem overlap_absorption {C h ε g χ ρ b : ℝ} (hC : |h| ≤ C) (he : 0 ≤ ε) :
    (kappa C / 2) * overlapEnergy h ε g χ ρ ≤
      overlapTest h ε g χ ρ b + 2 * (b * h) ^ 2 := by
  let G := χ * active h ε g
  let v := truncation h ε
  have hv : 0 ≤ v := le_max_right _ _
  have hv' : v ≤ |h| := max_le (sub_le_self _ he) (abs_nonneg _)
  have hC' : 0 ≤ C := (abs_nonneg _).trans hC
  have hk := kappa_pos C
  obtain ⟨c, hc, _, hlin⟩ := linearization (x := 0) (by simpa using hC') hC
  have hz : reaction 0 = 0 := by simp [reaction]
  rw [hz, sub_zero, sub_zero] at hlin
  have hreact : 2 * kappa C * v ≤ |reaction h| := by
    rw [hlin, abs_mul]
    exact mul_le_mul (hc.trans (le_abs_self _)) hv' hv (abs_nonneg _)
  have hpot := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreact hv)
    (sq_nonneg (χ * ρ))
  have hcut := sq_nonneg (|G| - 2 * |b| * v)
  have hcut' : 2 * |G| * (|b| * v) ≤ G ^ 2 / 2 + 2 * (b * h) ^ 2 := by
    have hsq : v ^ 2 ≤ h ^ 2 := by simpa using pow_le_pow_left₀ hv hv' 2
    have hbsq : |b| ^ 2 * v ^ 2 ≤ (b * h) ^ 2 := by
      rw [sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    linarith only [hcut, hbsq, sq_abs G]
  have hg := mul_le_mul_of_nonneg_right (kappa_le_one hC') (sq_nonneg G)
  have hp := mul_nonneg hk.le (sq_nonneg (χ * ρ * v))
  change (kappa C / 2) * (G ^ 2 + (χ * ρ * v) ^ 2) ≤
    G ^ 2 + (χ * ρ) ^ 2 * |reaction h| * v - 2 * |G| * (|b| * v) + _
  linarith only [hpot, hcut', hg, hp]

private theorem overlap_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {h g : ℝ} (hz : h = 0 → g = 0) (χ ρ : ℝ) :
    Tendsto (fun n => overlapEnergy h (ε n) g χ ρ) atTop
      (𝓝 (energy (χ * g) (χ * ρ) h)) := by
  have hg : Tendsto (fun n => active h (ε n) g) atTop (𝓝 g) := by
    apply tendsto_const_nhds.congr'
    by_cases hh : h = 0
    · exact Eventually.of_forall fun n => by simp [active, hz hh]
    · filter_upwards [hε.eventually (gt_mem_nhds (abs_pos.mpr hh))] with n hn
      exact (if_pos hn).symm
  have hv : Tendsto (fun n => truncation h (ε n)) atTop (𝓝 |h|) := by
    simpa [truncation, max_eq_left (abs_nonneg h)] using
      (((tendsto_const_nhds (x := |h|)).sub hε).max (tendsto_const_nhds (x := (0 : ℝ))))
  have ht := ((hg.const_mul χ).pow 2).add ((hv.const_mul (χ * ρ)).pow 2)
  simpa [overlapEnergy, energy, mul_pow, sq_abs] using ht

/-- Equation (4), from the compactly supported weak tests for positive
thresholds decreasing to zero. Only integrability of the truncated energies
is required as input. The condition on the zero set records that a derivative
vanishes almost everywhere on the corresponding level set. -/
theorem overlap_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ε : ℕ → ℝ} {h g χ ρ b : X → ℝ} {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ n, 0 < ε n)
    (hz : ∀ᵐ x ∂μ, h x = 0 → g x = 0)
    (hcut : Integrable (fun x => (b x * h x) ^ 2) μ)
    (hd : ∀ n, Integrable (fun x => overlapEnergy (h x) (ε n) (g x) (χ x) (ρ x)) μ)
    (hi : ∀ n, Integrable (fun x => overlapTest (h x) (ε n) (g x) (χ x) (ρ x) (b x)) μ)
    (hw : ∀ n, ∫ x, overlapTest (h x) (ε n) (g x) (χ x) (ρ x) (b x) ∂μ ≤ 0) :
    Integrable (fun x => energy (χ x * g x) (χ x * ρ x) (h x)) μ := by
  let r : X → ℝ := fun x => 2 * (b x * h x) ^ 2
  refine finite_energy_of_test (err := fun _ => r) (B := ∫ x, r x ∂μ)
    (half_pos (kappa_pos C)) hd (fun _ _ => energy_nonneg _ _ _) hi
    (fun _ => hcut.const_mul 2) hw (fun _ => le_rfl)
    (fun n x => overlap_absorption (hC x) (he n).le) ?_
  filter_upwards [hz] with x hx
  exact overlap_tendsto hε hx _ _

end Overlap

section Area

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Part V, p. 6. The annuli live on the complement of the deleted set.
The lower area bound is supplied by its local zero-area property. The density
bound is the comparison with the twice-punctured plane. The radial function
can be the distance to any transverse accumulation point. -/
theorem infinite_area [IsFiniteMeasure μ]
    {A : ℕ → Set X} {radius : X → ℝ} {r : ℕ → ℝ} {ρ : X → ℝ} {k c : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hr : ∀ n, 0 < r n)
    (hstep : ∀ n, r (n + 1) ≤ r n / 4)
    (hm : ∀ n, MeasurableSet (A n))
    (hann : ∀ n x, x ∈ A n → 2 * r n < radius x ∧ radius x < 3 * r n)
    (ha : ∀ n, k * (r n) ^ 2 ≤ μ.real (A n))
    (hρ : ∀ n x, x ∈ A n → c / r n ≤ ρ x) :
    ¬ Integrable (fun x => ρ x ^ 2) μ := by
  intro hi
  have hr' : Antitone r :=
    antitone_nat_of_succ_le fun n => by linarith [hstep n, hr n]
  have hsep : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hl := hr' (show i + 1 ≤ j from hij)
    linarith only [hl, hr i, hstep i, (hann i x hxi).1, (hann j x hxj).2]
  have hmass : ∀ n, k * c ^ 2 ≤ ∫ x in A n, ρ x ^ 2 ∂μ := by
    intro n
    have rp := hr n
    calc
      k * c ^ 2 = (c / r n) ^ 2 * (k * r n ^ 2) := by field_simp; ring
      _ ≤ (c / r n) ^ 2 * μ.real (A n) :=
        mul_le_mul_of_nonneg_left (ha n) (sq_nonneg _)
      _ ≤ ∫ x in A n, ρ x ^ 2 ∂μ :=
        setIntegral_ge_of_const_le (hm n) (measure_ne_top μ (A n))
          (fun x hx => pow_le_pow_left₀ (by positivity) (hρ n x hx) 2) hi.integrableOn
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, ρ x ^ 2 ∂μ) / (k * c ^ 2))
  rw [div_lt_iff₀ (by positivity)] at hN
  apply not_le_of_gt hN
  calc
    (N : ℝ) * (k * c ^ 2) = ∑ _ ∈ Finset.range N, k * c ^ 2 := by simp
    _ ≤ ∑ i ∈ Finset.range N, ∫ x in A i, ρ x ^ 2 ∂μ :=
      Finset.sum_le_sum fun i _ => hmass i
    _ = ∫ x in ⋃ i ∈ Finset.range N, A i, ρ x ^ 2 ∂μ := by
      symm
      refine integral_finset_biUnion _ (fun i _ => hm i) ?_ (fun _ _ => hi.integrableOn)
      intro i _ j _ hij
      exact (lt_or_gt_of_ne hij).elim hsep (fun h => (hsep h).symm)
    _ ≤ ∫ x, ρ x ^ 2 ∂μ :=
      setIntegral_le_integral hi (Eventually.of_forall fun x => sq_nonneg _)

end Area

section PlaqueDerivative

/-- The translated potential in (10). The step is taken along a plaque, so
the transverse density `ρ` does not change. The coefficient is bounded
uniformly in the step, including when the two values of `q` agree. -/
theorem difference_potential {C q q' : ℝ} (hq : |q| ≤ C) (hq' : |q'| ≤ C)
    (b b' ρ h : ℝ) :
    ∃ c, 2 * kappa C ≤ c ∧ c ≤ 2 * Real.exp (2 * C) ∧
      (b' * ρ ^ 2 * reaction q' - b * ρ ^ 2 * reaction q) / h =
        b' * ρ ^ 2 * c * ((q' - q) / h) + ((b' - b) / h) * ρ ^ 2 * reaction q := by
  obtain ⟨c, hlow, hhigh, he⟩ := linearization hq hq'
  refine ⟨c, hlow, hhigh, ?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  ring

/-- The two derivative errors and the potential error on p. 8 are estimated
by this weak integrand. The variables represent, in order,
`χ |∇wₕ|`, `χ λ wₕ`, `χ |∇q|`, `χ λ q`, and `|∇χ| wₕ`.
`k` is a common lower ellipticity/coercivity constant. -/
def derivativeTest (k C u v a b z : ℝ) : ℝ :=
  k * (u ^ 2 + v ^ 2) - C * ((|u| + |z|) * (|a| + |z|) + |v| * |b|)

private theorem derivative_aux (u v a b z : ℝ) {k C : ℝ} (hk : 0 < k) (hc : 0 ≤ C) :
    k ^ 2 / 2 * (u ^ 2 + v ^ 2) ≤
      k * (k * (u ^ 2 + v ^ 2) - C * ((u + z) * (a + z) + v * b)) +
      (C ^ 2 + 2 * k * C) * (a ^ 2 + b ^ 2 + z ^ 2) := by
  have hd := mul_nonneg hk.le hc
  linarith only [sq_nonneg (k * u - C * (a + z)), sq_nonneg (k * v - C * b),
    mul_nonneg (sq_nonneg C) (sq_nonneg (a - z)), mul_nonneg (sq_nonneg C) (sq_nonneg b),
    mul_nonneg hd (sq_nonneg (a - z)), mul_nonneg hd (sq_nonneg a),
    mul_nonneg hd (sq_nonneg b), mul_nonneg hd (sq_nonneg z)]

theorem derivative_absorption (u v a b z : ℝ) {k C : ℝ} (hk : 0 < k) (hc : 0 ≤ C) :
    k ^ 2 / 2 * (u ^ 2 + v ^ 2) ≤
      k * derivativeTest k C u v a b z +
      (C ^ 2 + 2 * k * C) * (a ^ 2 + b ^ 2 + z ^ 2) := by
  simpa only [derivativeTest, sq_abs] using derivative_aux |u| |v| |a| |b| |z| hk hc

/-- The uniform-in-step estimate of p. 8 and its limit. Inputs are the
integrable fixed-step terms, the integrated weak inequality after cutoff,
the uniform L² bound `B` on `|∇χ| wₕ`, and convergence to the derivative.
In particular, no uniform bound on the sought derivatives is an input. -/
theorem derivative_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v z : ℕ → X → ℝ} {a b U V : X → ℝ} {k C B : ℝ}
    (hk : 0 < k) (hc : 0 ≤ C)
    (hab : Integrable (fun x => a x ^ 2 + b x ^ 2) μ)
    (hz : ∀ n, Integrable (fun x => z n x ^ 2) μ)
    (hb : ∀ n, ∫ x, z n x ^ 2 ∂μ ≤ B)
    (hd : ∀ n, Integrable (fun x => u n x ^ 2 + v n x ^ 2) μ)
    (hi : ∀ n, Integrable (fun x => derivativeTest k C (u n x) (v n x) (a x) (b x) (z n x)) μ)
    (hw : ∀ n, ∫ x, derivativeTest k C (u n x) (v n x) (a x) (b x) (z n x) ∂μ ≤ 0)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (U x)) ∧
      Tendsto (fun n => v n x) atTop (𝓝 (V x))) :
    Integrable (fun x => U x ^ 2 + V x ^ 2) μ := by
  let D := C ^ 2 + 2 * k * C
  have hD : 0 ≤ D := by unfold D; positivity
  let r : ℕ → X → ℝ := fun n x => D * (a x ^ 2 + b x ^ 2 + z n x ^ 2)
  have hr : ∀ n, Integrable (r n) μ := fun n => (hab.add (hz n)).const_mul D
  refine finite_energy_of_test (B := D * ((∫ x, a x ^ 2 + b x ^ 2 ∂μ) + B))
    (half_pos (pow_pos hk 2)) hd (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n => (hi n).const_mul k) hr ?_ ?_ (fun _ _ => derivative_absorption _ _ _ _ _ hk hc) ?_
  · intro n
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (hw n)
  · intro n
    dsimp [r]
    rw [integral_const_mul, integral_add hab (hz n)]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hb n) _) hD
  · filter_upwards [ht] with x hx
    exact (hx.1.pow 2).add (hx.2.pow 2)

end PlaqueDerivative

/-- Part V, p. 10. Assemble finitely many instances of `derivative_energy`
(indexed by box and plaque coordinate). Use this once with `A = m |η|` and
once with `A = |dη|`. The lift and its bounded derivative enter through the
pointwise geometric bound, with an integrable compact-core remainder. -/
theorem envelope_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Fintype ι] {U V : ι → X → ℝ} {A core : X → ℝ} {C : ℝ}
    (hder : ∀ i, Integrable (fun x => U i x ^ 2 + V i x ^ 2) μ)
    (hcore : Integrable core μ)
    (hm : AEStronglyMeasurable (fun x => A x ^ 2) μ)
    (hbound : ∀ᵐ x ∂μ, A x ^ 2 ≤ core x + C * ∑ i, (U i x ^ 2 + V i x ^ 2)) :
    Integrable (fun x => A x ^ 2) μ := by
  have hs := integrable_finset_sum Finset.univ
    (f := fun i x => U i x ^ 2 + V i x ^ 2) (fun i _ => hder i)
  refine (hcore.add (hs.const_mul C)).mono' hm ?_
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hx

section Forcing

variable {ι : Type*} [Fintype ι]

/-- Nonlinear bracket in the first line of (5). Subtracting one on both
sides of the weighted reaction average is harmless by the partition identity. -/
def gap (w h : ι → ℝ) : ℝ :=
  (∑ i, w i * reaction (h i)) - reaction (∑ i, w i * h i)

private theorem weighted_square {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (u : ι → ℝ) :
    (∑ i, w i * u i) ^ 2 ≤ ∑ i, w i * (u i) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (f := w) (g := fun i => w i * (u i) ^ 2) (r := fun i => w i * u i)
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun _ _ => by ring)
  simpa only [h1, one_mul] using h

private theorem reaction_sq {u C : ℝ} (hu : |u| ≤ C) :
    reaction u ^ 2 ≤ (2 * Real.exp (2 * C)) ^ 2 * u ^ 2 := by
  have hc : 0 ≤ C := (abs_nonneg _).trans hu
  obtain ⟨c, hl, hh, he⟩ := linearization (x := 0) (by simpa using hc) hu
  have hz : reaction 0 = 0 := by simp [reaction]
  rw [hz, sub_zero, sub_zero] at he
  have hp : 0 ≤ c := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (kappa_pos C).le).trans hl
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh 2) (sq_nonneg _)

/-- Bound the full nonlinear bracket using only the overlap values. -/
theorem gap_bound {C : ℝ} {w h : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hh : ∀ i, |h i| ≤ C) :
    gap w h ^ 2 ≤ 4 * (2 * Real.exp (2 * C)) ^ 2 * ∑ i, h i ^ 2 := by
  let D := 2 * Real.exp (2 * C)
  let v := ∑ i, w i * h i
  have hv : |v| ≤ C := by
    calc
      |v| ≤ ∑ i, |w i * h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * C := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hh i) (hw i)
      _ = C := by rw [← Finset.sum_mul, h1, one_mul]
  have hs : ∑ i, w i * (h i) ^ 2 ≤ ∑ i, h i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans_eq h1
  have ha : (∑ i, w i * reaction (h i)) ^ 2 ≤ D ^ 2 * ∑ i, h i ^ 2 := by
    refine (weighted_square hw h1 (fun i => reaction (h i))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg D))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (D ^ 2)]
    exact mul_le_mul_of_nonneg_left (reaction_sq (hh i)) (hw i)
  have hb : reaction v ^ 2 ≤ D ^ 2 * ∑ i, h i ^ 2 :=
    (reaction_sq hv).trans
      (mul_le_mul_of_nonneg_left ((weighted_square hw h1 h).trans hs) (sq_nonneg D))
  change ((∑ i, w i * reaction (h i)) - reaction v) ^ 2 ≤ 4 * D ^ 2 * ∑ i, h i ^ 2
  linarith only [ha, hb, sq_nonneg ((∑ i, w i * reaction (h i)) + reaction v)]

/-- Part V, pp. 5–7. Produce exactly the weighted integrability input of
`exhaustion_energy`. Here `A = a λ²/m` and `r` denotes the cutoff-derivative
terms of (5) divided by `m`. The hypotheses are local to one box. -/
theorem forcing_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w h : ι → X → ℝ} {A ρ f m r : X → ℝ} {C K : ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ x, ∑ i, w i x = 1)
    (hh : ∀ i x, |h i x| ≤ C) (hA : ∀ x, |A x| ≤ K * ρ x)
    (hi : ∀ i, Integrable (fun x => (ρ x * h i x) ^ 2) μ)
    (hr : Integrable (fun x => r x ^ 2) μ)
    (hmeas : AEStronglyMeasurable (fun x => (f x / m x) ^ 2) μ)
    (heq : ∀ x, f x / m x = A x * gap (fun i => w i x) (fun i => h i x) + r x) :
    Integrable (fun x => (f x / m x) ^ 2) μ := by
  let D := 4 * (2 * Real.exp (2 * C)) ^ 2
  have hs := integrable_finset_sum Finset.univ
    (f := fun i x => (ρ x * h i x) ^ 2) (fun i _ => hi i)
  refine ((hs.const_mul (2 * K ^ 2 * D)).add (hr.const_mul 2)).mono' hmeas ?_
  apply Eventually.of_forall
  intro x
  let G := gap (fun i => w i x) (fun i => h i x)
  have hG : G ^ 2 ≤ D * ∑ i, h i x ^ 2 :=
    gap_bound (fun i => hw i x) (h1 x) (fun i => hh i x)
  have ha : A x ^ 2 ≤ (K * ρ x) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
  have hb := mul_le_mul ha hG (sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), heq]
  change (A x * G + r x) ^ 2 ≤ 2 * K ^ 2 * D * (∑ i, (ρ x * h i x) ^ 2) + 2 * r x ^ 2
  simp only [mul_pow, ← Finset.mul_sum]
  linarith only [hb, sq_nonneg (A x * G - r x)]

end Forcing

end Levi.Transverse
end
