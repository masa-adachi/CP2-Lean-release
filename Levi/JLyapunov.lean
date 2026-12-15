import Levi.JBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A Lyapunov function on the radial ratios of the Jouanolou field

We compute the directional derivative on the cone, allowing an arbitrary
radial normalization. The common normalization cancels in both ratios.
At equal phases the mixed terms cancel as in Corrêa–Reis, Lemma 23.
Only strict negativity away from the diagonal is needed here.
-/

noncomputable section
namespace Levi.CP2.Jouanolou

def V (d : ℕ) (r : Tri) : ℝ :=
  let x := r 0 / r 2
  let y := r 1 / r 2
  ((x ^ (d+1) - 1) / ((d+1:ℕ) : ℝ) - (x - 1)) +
    ((y ^ d - 1) / (d:ℝ) - Real.log y)

def slope (d : ℕ) (r θ : Tri) : ℝ :=
  let x := r 0 / r 2
  let y := r 1 / r 2
  let c := fun i => Real.cos (beta d θ i)
  r 2 ^ d / r 2 * ((x ^ d - 1) * (y ^ d * c 0 - x * x ^ d * c 2) +
    ((y ^ d - 1) / y) * (c 1 - y * x ^ d * c 2))

variable {d : ℕ} {r θ : Tri}

theorem V_continuousAt (d : ℕ) (hr : ∀ i, 0 < r i) : ContinuousAt (V d) r := by
  have hx : ContinuousAt (fun r : Tri => r 0 / r 2) r :=
    (continuous_apply 0).continuousAt.div (continuous_apply 2).continuousAt (hr 2).ne'
  have hy : ContinuousAt (fun r : Tri => r 1 / r 2) r :=
    (continuous_apply 1).continuousAt.div (continuous_apply 2).continuousAt (hr 2).ne'
  exact ((((hx.pow (d+1)).sub continuousAt_const).div_const _).sub (hx.sub continuousAt_const)).add
    ((((hy.pow d).sub continuousAt_const).div_const _).sub (hy.log (div_pos (hr 1) (hr 2)).ne'))

theorem slope_continuousAt (d : ℕ) (hr : ∀ i, 0 < r i) (θ : Tri) :
    ContinuousAt (fun p : Tri × Tri => slope d p.1 p.2) (r,θ) := by
  have h (i : Fin 3) : ContinuousAt (fun p : Tri × Tri => p.1 i) (r,θ) :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hcos (i : Fin 3) : ContinuousAt (fun p : Tri × Tri => Real.cos (beta d p.2 i)) (r,θ) := by
    apply Continuous.continuousAt
    unfold beta mid hi lo
    fun_prop
  have hx := (h 0).div (h 2) (hr 2).ne'
  have hy := (h 1).div (h 2) (hr 2).ne'
  exact (((h 2).pow d).div (h 2) (hr 2).ne').mul
    ((((hx.pow d).sub continuousAt_const).mul
      (((hy.pow d).mul (hcos 0)).sub ((hx.mul (hx.pow d)).mul (hcos 2)))).add
      ((((hy.pow d).sub continuousAt_const).div hy (div_pos (hr 1) (hr 2)).ne').mul
        ((hcos 1).sub ((hy.mul (hx.pow d)).mul (hcos 2)))))

private theorem ratio_vel (d : ℕ) (x y z w a b C : ℝ) (hz : z ≠ 0) :
    ((y ^ d * a - x * C) * z - x * (w ^ d * b - z * C)) / z ^ 2 =
      z ^ d / z * ((y/z)^d * a - x/z * (w/z)^d * b) := by
  rw [div_pow,div_pow]
  field_simp
  ring

private theorem x_part {f : ℝ → ℝ} {a : ℝ} (d : ℕ) (h : HasDerivAt f a 0) :
    HasDerivAt (fun t => (f t ^ (d+1) - 1) / ((d+1:ℕ) : ℝ) - (f t - 1))
      ((f 0 ^ d - 1) * a) 0 := by
  apply ((((h.pow (d+1)).sub_const 1).div_const _).sub (h.sub_const 1)).congr_deriv
  rw [Nat.add_sub_cancel]
  have hn : ((d+1:ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem y_part {f : ℝ → ℝ} {a : ℝ} (hd : 2 ≤ d) (h : HasDerivAt f a 0) (hf : f 0 ≠ 0) :
    HasDerivAt (fun t => (f t ^ d - 1) / (d:ℝ) - Real.log (f t))
      (((f 0 ^ d - 1) / f 0) * a) 0 := by
  apply ((((h.pow d).sub_const 1).div_const _).sub (h.log hf)).congr_deriv
  have hn : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : f 0 ^ d = f 0 ^ (d - 1) * f 0 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [he]
  field_simp
  ring

theorem V_hasDerivAt (hd : 2 ≤ d) (hr : ∀ i, 0 < r i) {R : ℝ → Tri} (hR : R 0 = r)
    {C : ℝ} (hvel : ∀ i, HasDerivAt (fun t => R t i)
      ((r (i+1))^d * Real.cos (beta d θ i) - r i * C) 0) :
    HasDerivAt (fun t => V d (R t)) (slope d r θ) 0 := by
  have hn : R 0 2 ≠ 0 := hR.symm ▸ (hr 2).ne'
  have hx := (hvel 0).div (hvel 2) hn
  have hy := (hvel 1).div (hvel 2) hn
  have hp : R 0 1 / R 0 2 ≠ 0 := by rw [hR]; exact (div_pos (hr 1) (hr 2)).ne'
  apply ((x_part d hx).add (y_part hd hy hp)).congr_deriv
  simp only [hR,show (0:Fin 3) + 1 = 1 from rfl,show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl]
  rw [ratio_vel _ _ _ _ _ _ _ _ (hr 2).ne',ratio_vel _ _ _ _ _ _ _ _ (hr 2).ne',
    div_self (hr 2).ne',one_pow,one_mul]
  unfold slope
  ring

private theorem power_pair {x : ℝ} {m n : ℕ} (hx : 0 < x) (he : x ≠ 1)
    (hm : m ≠ 0) (hn : n ≠ 0) : 0 < (x ^ m - 1) * (x ^ n - 1) := by
  rcases lt_or_gt_of_ne he with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (pow_lt_one₀ hx.le h hm))
      (sub_neg.mpr (pow_lt_one₀ hx.le h hn))
  · exact mul_pos (sub_pos.mpr (one_lt_pow₀ h hm)) (sub_pos.mpr (one_lt_pow₀ h hn))

private theorem dissipation (hd : 2 ≤ d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : ¬ (x = 1 ∧ y = 1)) :
    0 < (x ^ d - 1) * (x ^ (d+1) - 1) + (y ^ d - 1) * (y - 1) / y := by
  have hd' : d ≠ 0 := by omega
  have hpos (he : y ≠ 1) : 0 < (y ^ d - 1) * (y - 1) / y := by
    apply div_pos _ hy
    simpa only [pow_one] using power_pair hy he hd' (one_ne_zero : (1:ℕ) ≠ 0)
  by_cases he : x = 1
  · simpa only [he,one_pow,sub_self,zero_mul,zero_add] using hpos (fun h => hne ⟨he,h⟩)
  · apply add_pos_of_pos_of_nonneg (power_pair hx he hd' (by omega))
    by_cases he' : y = 1
    · simp [he']
    · exact (hpos he').le

/-- On the positive ray the mixed terms cancel exactly. -/
theorem slope_zero_phase (d : ℕ) (hr : ∀ i, 0 < r i) :
    slope d r 0 =
      let x := r 0 / r 2
      let y := r 1 / r 2
      r 2 ^ d / r 2 * (-((x ^ d - 1) * (x ^ (d+1) - 1) + (y ^ d - 1) * (y - 1) / y)) := by
  have hzero (i : Fin 3) : Real.cos (beta d 0 i) = 1 := by simp [beta,mid,hi,lo]
  simp only [slope,hzero,mul_one,pow_succ']
  congr 1
  generalize hx : r 0 / r 2 = x
  have hy := (div_pos (hr 1) (hr 2)).ne'
  generalize r 1 / r 2 = y at *
  field_simp
  ring

theorem slope_neg (hd : 2 ≤ d) (hr : ∀ i, 0 < r i)
    (hne : ¬ (r 0 = r 2 ∧ r 1 = r 2)) : slope d r 0 < 0 := by
  rw [slope_zero_phase d hr]
  apply mul_neg_of_pos_of_neg (div_pos (pow_pos (hr 2) d) (hr 2))
  apply neg_neg_of_pos
  apply dissipation hd (div_pos (hr 0) (hr 2)) (div_pos (hr 1) (hr 2))
  simp only [div_eq_one_iff_eq (hr 2).ne']
  exact hne

end Levi.CP2.Jouanolou
