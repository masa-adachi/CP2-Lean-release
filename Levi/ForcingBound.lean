import Levi.LocalGluing
import Levi.ProductRemainder

/-!
# The weighted forcing estimate, (3.5)–(3.6)
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse

private def gapConst := 4 * (2 * Real.exp (2 * 1)) ^ 2

private theorem gap_scaled {n : ℕ} {w h d : Fin n → ℝ} (ρ : ℝ)
    (hw : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1) (hh : ∀ l, |h l| ≤ 1) :
    (ρ * ((∑ l, w l * Real.exp (2 * h l)) - Real.exp (2 * ∑ l, w l * h l))) ^ 2 ≤
      gapConst * ∑ l, (d l ^ 2 + (ρ * h l) ^ 2) := by
  have he : (∑ l, w l * Real.exp (2 * h l)) - Real.exp (2 * ∑ l, w l * h l) = gap w h := by
    simp only [gap,reaction,mul_sub,mul_one,Finset.sum_sub_distrib,hw1]
    ring
  have hp : 0 ≤ gapConst := by unfold gapConst; positivity
  rw [he,mul_pow]
  calc
    _ ≤ ρ ^ 2 * (gapConst * ∑ l, h l ^ 2) :=
      mul_le_mul_of_nonneg_left (gap_bound hw hw1 hh) (sq_nonneg _)
    _ = gapConst * ∑ l, (ρ * h l) ^ 2 := by
      simp_rw [mul_pow,← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun l _ => le_add_of_nonneg_left (sq_nonneg _))) hp

private theorem weighted_sq {a ρ e q u v r c L G D H : ℝ}
    (hc : 0 < c) (hl : c * ρ ^ 2 ≤ e) (ha : a ^ 2 ≤ L) (hg : 0 ≤ G)
    (hh : 0 ≤ H) (he : e = a * ρ ^ 2 * v) (hq : q = a * ρ ^ 2 * u + r)
    (hu : (ρ * (u - v)) ^ 2 ≤ D * G) (hr : r ^ 2 ≤ H * G) :
    ((q - e) / Real.sqrt (1 + e)) ^ 2 ≤ (2 * L / c * D + 2 * H) * G := by
  have hep := (mul_nonneg hc.le (sq_nonneg ρ)).trans hl
  have h1 : 0 < 1 + e := by positivity
  have hlp := (sq_nonneg a).trans ha
  have hρ : ρ ^ 2 ≤ (1 + e) / c := (le_div_iff₀ hc).mpr (by linarith)
  have hu' : (a * ρ * (ρ * (u - v))) ^ 2 ≤ L * ((1 + e) / c) * (D * G) := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul ha hρ (sq_nonneg _) hlp) hu (sq_nonneg _) (by positivity)
  have hr' : r ^ 2 ≤ (1 + e) * (H * G) :=
    hr.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [div_pow,Real.sq_sqrt h1.le,div_le_iff₀ h1]
  have eq : q - e = a * ρ * (ρ * (u - v)) + r := by rw [hq,he]; ring
  rw [eq]
  calc
    _ ≤ 2 * (a * ρ * (ρ * (u - v))) ^ 2 + 2 * r ^ 2 := by
      nlinarith only [sq_nonneg (a * ρ * (ρ * (u - v)) - r)]
    _ ≤ 2 * (L * ((1 + e) / c) * (D * G)) + 2 * ((1 + e) * (H * G)) := by
      linarith only [hu',hr']
    _ = _ := by ring

namespace Expansion
variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Q E : P → ℝ}
variable (S : Expansion B K Q E x i)

/-- The constant is uniform on a neighborhood, including points arbitrarily
close to the deleted set. -/
theorem forcing_bound (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[Kᶜ] x, ((Q y - E y) / Real.sqrt (1 + E y)) ^ 2 ≤ C * S.total y := by
  have ha : Tendsto (fun y => S.a y ^ 2) (𝓝[Kᶜ] x) (𝓝 (S.a x ^ 2)) :=
    (S.ca.continuousWithinAt (s := Kᶜ) |>.tendsto).pow 2
  have hs : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, |(S.T l).logRatio (B.t i y)| ≤ 1 := by
    apply eventually_all.mpr
    intro l
    have ht := ((S.T l).log_zero hk hx hi (S.src l)).abs
    rw [abs_zero] at ht
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨2 * (S.a x ^ 2 + 1) / (S.a x / 2) * gapConst + 2 * (10 * S.n * S.M ^ 2),?_⟩
  filter_upwards [S.lower hk hx hi,ha.eventually (ge_mem_nhds (lt_add_one _)),
    (offTrace_density_top hk hx hi).eventually (eventually_ge_atTop 1),
    S.length,S.curvature,S.weights,S.coeff,hs] with y hl hay hρ he hq hw hb hsmall
  exact weighted_sq (half_pos S.pos) hl hay (S.total_nonneg y)
    (by positivity) he hq
    (gap_scaled (w := fun l => S.w l y) (d := fun l => ‖fderiv ℝ (S.T l).logRatio (B.t i y)‖)
      (h := fun l => (S.T l).logRatio (B.t i y)) _ hw.1 hw.2 hsmall)
    (product_remainder_bound (a := fun l => S.mixed l y) (b := fun l => S.lap l y)
      (d := fun l => ‖fderiv ℝ (S.T l).logRatio (B.t i y)‖)
      (h := fun l => (S.T l).logRatio (B.t i y)) hρ
      (fun l => (hb l).1) (fun l => (hb l).2))

end Expansion
end Levi.CP2
