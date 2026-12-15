import Levi.JBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strict descent of the angular spread for the cyclic field

The phase choice is the median choice of Corrêa–Reis, Lemma 18. Along a
curve with this initial velocity, every active pair has a strictly negative
derivative when the spread is positive. This works also at ties and uses
no differentiability of the maximum as a function of time.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Filter Set Topology

theorem le_hi (θ : Tri) (i : Fin 3) : θ i ≤ hi θ := by
  unfold hi
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem lo_le (θ : Tri) (i : Fin 3) : lo θ ≤ θ i := by
  unfold lo
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem exists_hi (θ : Tri) : ∃ i, θ i = hi θ := by
  unfold hi
  rcases max_choice (max (θ 0) (θ 1)) (θ 2) with h|h
  · rcases max_choice (θ 0) (θ 1) with h'|h'
    · exact ⟨0, (h.trans h').symm⟩
    · exact ⟨1, (h.trans h').symm⟩
  · exact ⟨2,h.symm⟩

theorem exists_lo (θ : Tri) : ∃ i, θ i = lo θ := by
  unfold lo
  rcases min_choice (min (θ 0) (θ 1)) (θ 2) with h|h
  · rcases min_choice (θ 0) (θ 1) with h'|h'
    · exact ⟨0, (h.trans h').symm⟩
    · exact ⟨1, (h.trans h').symm⟩
  · exact ⟨2,h.symm⟩

theorem spread_nonneg (θ : Tri) : 0 ≤ spread θ :=
  sub_nonneg.mpr ((lo_le θ 0).trans (le_hi θ 0))

theorem sub_le_spread (θ : Tri) (i j : Fin 3) : θ i - θ j ≤ spread θ :=
  sub_le_sub (le_hi θ i) (lo_le θ j)

theorem spread_lt_iff {θ : Tri} {b : ℝ} : spread θ < b ↔ ∀ i j, θ i - θ j < b := by
  refine ⟨fun h i j => (sub_le_spread θ i j).trans_lt h, fun h => ?_⟩
  obtain ⟨i,hi'⟩ := exists_hi θ
  obtain ⟨j,lo'⟩ := exists_lo θ
  simpa only [hi',lo',spread] using h i j

theorem continuous_hi : Continuous hi :=
  ((continuous_apply 0).max (continuous_apply 1)).max (continuous_apply 2)

theorem continuous_lo : Continuous lo :=
  ((continuous_apply 0).min (continuous_apply 1)).min (continuous_apply 2)

theorem continuous_spread : Continuous spread := continuous_hi.sub continuous_lo

theorem continuous_mid : Continuous mid :=
  ((((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)).sub
    continuous_hi).sub continuous_lo

theorem continuous_beta (d : ℕ) (i : Fin 3) : Continuous (fun θ => beta d θ i) :=
  (continuous_const.mul ((continuous_apply (i+1)).sub continuous_mid)).sub
    ((continuous_apply i).sub continuous_mid)

private theorem cyclic_sum (θ : Tri) (i : Fin 3) :
    θ i + θ (i+1) + θ (i+2) = hi θ + mid θ + lo θ := by
  have h : θ 0 + θ 1 + θ 2 = hi θ + mid θ + lo θ := by unfold mid; ring
  rw [← h]
  fin_cases i
  · rfl
  · change θ 1 + θ 2 + θ 0 = _
    ring
  · change θ 2 + θ 0 + θ 1 = _
    ring

theorem lo_le_mid (θ : Tri) : lo θ ≤ mid θ := by
  obtain ⟨i,hi'⟩ := exists_hi θ
  linarith only [hi',cyclic_sum θ i,lo_le θ (i+1),lo_le θ (i+2)]

theorem mid_le_hi (θ : Tri) : mid θ ≤ hi θ := by
  obtain ⟨i,lo'⟩ := exists_lo θ
  linarith only [lo',cyclic_sum θ i,le_hi θ (i+1),le_hi θ (i+2)]

variable {d : ℕ} {θ r : Tri}

theorem abs_beta_le (hd : 2 ≤ d) (θ : Tri) (i : Fin 3) :
    |beta d θ i| ≤ (d : ℝ) * spread θ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  unfold beta spread
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (lo_le θ (i+1)) hp, le_hi θ i,
      mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (mid_le_hi θ))]
  · linarith only [mul_le_mul_of_nonneg_left (le_hi θ (i+1)) hp, lo_le θ i,
      mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (lo_le_mid θ))]

theorem beta_hi {i : Fin 3} (h : θ i = hi θ) :
    beta d θ i ≤ -(hi θ - mid θ) := by
  have he : θ (i+1) ≤ mid θ := by linarith only [h,cyclic_sum θ i,lo_le θ (i+2)]
  unfold beta
  rw [h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d)
    (sub_nonpos.mpr he)]

theorem beta_lo {i : Fin 3} (h : θ i = lo θ) :
    mid θ - lo θ ≤ beta d θ i := by
  have he : mid θ ≤ θ (i+1) := by linarith only [h,cyclic_sum θ i,le_hi θ (i+2)]
  unfold beta
  rw [h]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr he)]

theorem active_decrease (hd : 2 ≤ d) (hr : ∀ i, 0 < r i) (hpos : 0 < spread θ)
    (hsmall : (d : ℝ) * spread θ < Real.pi / 2)
    {i j : Fin 3} (hij : θ i - θ j = spread θ) :
    r (i+1)^d / r i * Real.sin (beta d θ i) < r (j+1)^d / r j * Real.sin (beta d θ j) := by
  unfold spread at hij hpos
  have hi' : θ i = hi θ := by linarith only [hij,le_hi θ i,lo_le θ j]
  have lo' : θ j = lo θ := by linarith only [hij,le_hi θ i,lo_le θ j]
  have hi₁ := beta_hi (d := d) hi'
  have lo₁ := beta_lo (d := d) lo'
  have h : ∀ k, beta d θ k ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun k => abs_le.mp ((abs_beta_le hd θ k).trans hsmall.le)
  have hz : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_le.mp (by rw [abs_zero]; positivity)
  have hmax : beta d θ i ≤ 0 := by linarith only [hi₁,mid_le_hi θ]
  have hmin : 0 ≤ beta d θ j := by linarith only [lo₁,lo_le_mid θ]
  have hp (k : Fin 3) : 0 < r (k+1)^d / r k := div_pos (pow_pos (hr _) _) (hr _)
  rcases hmax.eq_or_lt with he|hl
  · have hs : 0 < beta d θ j := by linarith only [hi₁,lo₁,he,hpos]
    rw [he,Real.sin_zero,mul_zero]
    exact mul_pos (hp j) (by simpa using Real.strictMonoOn_sin hz (h j) hs)
  · apply lt_of_lt_of_le (b := 0)
    · exact mul_neg_of_pos_of_neg (hp i) (by simpa using Real.strictMonoOn_sin (h i) hz hl)
    · exact mul_nonneg (hp j).le (by simpa using Real.strictMonoOn_sin.monotoneOn hz (h j) hmin)

theorem right_decrease {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
    self_mem_nhdsWithin] with t h ht
  simp only [zero_add, smul_eq_mul] at h
  exact sub_neg.mp (neg_of_mul_neg_right h (inv_pos.mpr (show 0 < t from ht)).le)

theorem spread_decreases {Θ : ℝ → Tri} {c : ℝ} (hd : 2 ≤ d) (hr : ∀ i, 0 < r i)
    (hpos : 0 < spread θ) (hsmall : (d : ℝ)*spread θ < Real.pi / 2)
    (h0 : Θ 0 = θ)
    (hder : ∀ i : Fin 3, HasDerivAt (fun t => Θ t i)
      (r (i+1)^d / r i * Real.sin (beta d θ i) - c) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), spread (Θ t) < spread θ := by
  simp only [spread_lt_iff, Filter.eventually_all]
  intro i j
  have hh := (hder i).sub (hder j)
  rcases (sub_le_spread θ i j).eq_or_lt with he|hl
  · have hn := active_decrease hd hr hpos hsmall he
    simpa only [h0,he] using right_decrease hh (by linarith only [hn])
  · exact (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa only [h0] using hl : Θ 0 i - Θ 0 j < spread θ))

theorem spread_sub (θ : Tri) (c : ℝ) : spread (fun i => θ i - c) = spread θ := by
  simp only [spread, hi, lo, max_sub_sub_right, min_sub_sub_right, sub_sub_sub_cancel_right]

end Levi.CP2.Jouanolou
