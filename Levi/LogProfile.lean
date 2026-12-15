import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A scalar cutoff adapted to the punctured disk

For a distance r to the complement, the derivative of the unclipped profile
is exactly ε times the density of the comparison punctured disk of radius 8.
The profile vanishes on a neighborhood of zero, and clipping at zero preserves
the local Lipschitz bound.
-/

noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
open scoped NNReal

variable {ε r : ℝ}

def logProfile (ε r : ℝ) : ℝ :=
  if 0 < r then max 0 (1 - ε * Real.log (Real.log (8 / r))) else 0

private theorem log8_lower (h0 : 0 < r) (hr : r ≤ 2) : 1 ≤ Real.log (8 / r) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hl : (2:ℝ) * 2 ≤ 8 / r := (le_div_iff₀ h0).mpr (by linarith)
  refine le_trans ?_ (Real.log_le_log (by norm_num) hl)
  rw [Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem logProfile_range (he : 0 < ε) (hr : r ≤ 2) :
    logProfile ε r ∈ Icc (0:ℝ) 1 := by
  by_cases h0 : 0 < r
  · have hn := Real.log_nonneg (log8_lower h0 hr)
    rw [logProfile,if_pos h0]
    exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (mul_nonneg he.le hn))⟩
  · simp [logProfile,h0]

theorem logProfile_limit {α : Type*} {l : Filter α} {e : α → ℝ}
    (he : Tendsto e l (𝓝 0)) (hr : 0 < r) :
    Tendsto (fun n => logProfile (e n) r) l (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := (1:ℝ))).sub (he.mul_const (Real.log (Real.log (8 / r)))))
  simpa [logProfile,hr] using ht

theorem logProfile_zero (he : 0 < ε) : ∀ᶠ r in 𝓝 (0:ℝ), logProfile ε r = 0 := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 8 / Real.exp (Real.exp (1 / ε)) by positivity)]
    with r hr
  by_cases h0 : 0 < r
  · have hl : Real.exp (Real.exp (1 / ε)) ≤ 8 / r := by
      rw [le_div_iff₀ h0,mul_comm]
      exact ((lt_div_iff₀ (Real.exp_pos _)).mp hr).le
    have ha := Real.log_le_log (Real.exp_pos _) hl
    rw [Real.log_exp] at ha
    have hb := Real.log_le_log (Real.exp_pos _) ha
    rw [Real.log_exp,div_le_iff₀ he,mul_comm] at hb
    rw [logProfile,if_pos h0,max_eq_left (sub_nonpos.mpr hb)]
  · simp [logProfile,h0]

private theorem profile_deriv (h0 : 0 < r) (hl : 0 < Real.log (8 / r)) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - ε * Real.log (Real.log (8 / t)))
      (ε / (r * Real.log (8 / r))) r := by
  have hd := (hasDerivAt_const r (8:ℝ)).div (hasDerivAt_id' r) h0.ne'
  have h := (((hd.log (div_pos (by norm_num) h0).ne').log hl.ne').const_mul ε).const_sub 1
  convert h using 1
  field_simp
  ring

theorem logProfile_local (he : 0 < ε) (h0 : 0 < r) (hr : r ≤ 2) :
    ∃ K : ℝ≥0, (K:ℝ) ≤ 2 * ε / (r * Real.log (8/r)) ∧
      ∃ U ∈ 𝓝 r, LipschitzOnWith K (logProfile ε) U := by
  let d := fun x : ℝ => ε / (x * Real.log (8 / x))
  let K : ℝ≥0 := ⟨2 * ε / (r * Real.log (8 / r)),
    div_nonneg (by positivity)
      (mul_nonneg h0.le (zero_le_one.trans (log8_lower h0 hr)))⟩
  have hl : 0 < Real.log (8 / r) := zero_lt_one.trans_le (log8_lower h0 hr)
  have hc : ContinuousAt (fun x : ℝ => Real.log (8 / x)) r :=
    (continuousAt_const.div continuousAt_id h0.ne').log (div_pos (by norm_num) h0).ne'
  have hd : ContinuousAt d r := continuousAt_const.div
    (continuousAt_id.mul hc) (mul_pos h0 hl).ne'
  have hlt : d r < K := (div_lt_div_of_pos_right (by linarith : ε < 2 * ε) (mul_pos h0 hl))
  have hU : ∀ᶠ x in 𝓝 r, 0 < x ∧ 0 < Real.log (8 / x) ∧ d x < K :=
    (lt_mem_nhds h0).and ((hc.eventually (lt_mem_nhds hl)).and (hd.eventually (gt_mem_nhds hlt)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hb (x : ℝ) (hx : x ∈ ball r δ) : 0 < x ∧ 0 < Real.log (8 / x) ∧ d x < K :=
    hsub hx
  have hp : LipschitzOnWith K (fun t : ℝ => 1 - ε * Real.log (Real.log (8 / t))) (ball r δ) := by
    apply (convex_ball r δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := d)
    · exact fun x hx => (profile_deriv (hb x hx).1 (hb x hx).2.1 ε).hasDerivWithinAt
    intro x hx
    obtain ⟨hx0,hx1,hx2⟩ := hb x hx
    have hdx : 0 ≤ d x := (div_pos he (mul_pos hx0 hx1)).le
    rw [← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hdx]
    exact hx2.le
  have hp' := (LipschitzWith.id.const_max 0).comp_lipschitzOnWith hp
  rw [one_mul] at hp'
  refine ⟨K,le_rfl,ball r δ,ball_mem_nhds _ hδ,?_⟩
  intro x hx y hy
  rw [logProfile,if_pos (hb x hx).1,logProfile,if_pos (hb y hy).1]
  exact hp' hx hy

end Levi.Transverse
