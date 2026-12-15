import Levi.BoxComparison

/-!
# Local expansion in §3, equations (3.1) and (3.6)

The differential identities are explicit inputs. The density, logarithmic
ratios, gradients, and their limits are the ones of the flow boxes.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Q E : P → ℝ}

def boxDensity (B : Boxes P I) (K : Set P) (i : I) (y : P) :=
  diskDensity (offTrace B K i) (B.t i y)

/-- Local expansion of the length and curvature. The mixed term is the
pairing with the weight derivative and the last coefficient is the
Laplacian of the weight. Only local bounds on their coefficients occur. -/
structure Expansion (B : Boxes P I) (K : Set P) (Q E : P → ℝ) (x : P) (i : I) where
  n : ℕ
  j : Fin n → I
  src : ∀ l, x ∈ (B.e (j l)).source
  T : ∀ l, Transition B K i (j l) x
  w : Fin n → P → ℝ
  wcont : ∀ l, ContinuousAt (w l) x
  a : P → ℝ
  ca : ContinuousAt a x
  pos : 0 < a x
  mixed : Fin n → P → ℝ
  lap : Fin n → P → ℝ
  M : ℝ
  coeff : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, |mixed l y| ≤ M * ‖fderiv ℝ (T l).logRatio (B.t i y)‖ ∧
    |lap l y| ≤ M
  weights : ∀ᶠ y in 𝓝[Kᶜ] x, (∀ l, 0 ≤ w l y) ∧ ∑ l, w l y = 1
  length : ∀ᶠ y in 𝓝[Kᶜ] x, E y = a y * boxDensity B K i y ^ 2 *
    Real.exp (2 * ∑ l, w l y * (T l).logRatio (B.t i y))
  curvature : ∀ᶠ y in 𝓝[Kᶜ] x, Q y = a y * boxDensity B K i y ^ 2 *
    (∑ l, w l y * Real.exp (2 * (T l).logRatio (B.t i y))) +
    ∑ l, (2 * mixed l y + (T l).logRatio (B.t i y) * lap l y)

namespace Expansion
variable (S : Expansion B K Q E x i)

def total (y : P) := ∑ l, (S.T l).budget (B.t i y)

theorem total_nonneg (y : P) : 0 ≤ S.total y :=
  Finset.sum_nonneg (fun l _ => (S.T l).budget_nonneg _)

theorem total_small (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => S.total y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 0) := by
  have h (l : Fin S.n) : Tendsto
      (fun y => (S.T l).budget (B.t i y) / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 0) := by
    have hg := (S.T l).gradient_zero hk hl hx hi (S.src l)
    have hv := (S.T l).log_zero hk hx hi (S.src l)
    have ha := (hg.pow 2).add (hv.pow 2)
    norm_num at ha
    apply ha.congr'
    filter_upwards [(offTrace_density_top hk hx hi).eventually (eventually_gt_atTop 0)] with y hy
    simp only [Transition.budget,boxDensity]
    field_simp
    ring
  simp_rw [total,Finset.sum_div]
  simpa using tendsto_finset_sum Finset.univ (fun l _ => h l)

theorem value_zero (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => ∑ l, S.w l y * (S.T l).logRatio (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) := by
  have h (l : Fin S.n) := ((S.wcont l).continuousWithinAt (s := Kᶜ) |>.tendsto).mul
    ((S.T l).log_zero hk hx hi (S.src l))
  simpa only [mul_zero,Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun l _ => h l)

theorem length_limit (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => E y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 (S.a x)) := by
  have ht := (S.ca.continuousWithinAt (s := Kᶜ) |>.tendsto).mul
    (((S.value_zero hk hx hi).const_mul 2).rexp)
  simp only [mul_zero,Real.exp_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [S.length,(offTrace_density_top hk hx hi).eventually
    (eventually_gt_atTop 0)] with y he hy
  rw [he]
  unfold boxDensity
  field_simp
  ring

theorem lower (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∀ᶠ y in 𝓝[Kᶜ] x, S.a x / 2 * boxDensity B K i y ^ 2 ≤ E y := by
  have ht : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  filter_upwards [(S.length_limit hk hx hi).eventually (lt_mem_nhds (half_lt_self S.pos)),
    ht.eventually (eventually_gt_atTop 0)] with y he hy
  exact ((lt_div_iff₀ (pow_pos hy 2)).mp he).le

include S in
theorem growth (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto E (𝓝[Kᶜ] x) atTop := by
  have ht : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  exact tendsto_atTop_mono' _ (S.lower hk hx hi)
    (Tendsto.const_mul_atTop (half_pos S.pos) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))

end Expansion
end Levi.CP2
