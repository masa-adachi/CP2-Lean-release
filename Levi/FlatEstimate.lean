import Levi.FlatBump
import Levi.FlatMean
import Levi.FlatParts
import Levi.FlatCalculus

/-!
# An interior bound for one Cartesian derivative

The mean of a derivative at scale zero is its value at the center
times the positive mass of the test. The Laplacian controls the variation
of this mean up to radius r. Integration by parts at that radius controls
the remaining endpoint by the size of the function itself.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Metric MeasureTheory
open scoped ContDiff

private theorem scaled_mem {r t : ℝ} (ht : t ∈ Icc 0 r) (x : Vec) {y : Vec}
    (hy : y ∈ closedBall (0 : Vec) 1) : x + t • y ∈ closedBall x r := by
  rw [mem_closedBall,dist_zero_right] at hy
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 hy).trans ht.2

private theorem moment_bound {χ g : Vec → ℝ}
    (hc : Integrable χ volume) (hs : tsupport χ ⊆ closedBall (0 : Vec) 1)
    (hn : ∀ y, 0 ≤ χ y) {x : Vec} {r M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z ∈ closedBall x r, |g z| ≤ M) (i : Ax) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ‖∫ y, g (x + t • y) * (coordA i y * χ y) ∂volume‖ ≤ M * ∫ y, χ y ∂volume := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hc.const_mul M)
  refine Eventually.of_forall fun y => ?_
  by_cases hy : χ y = 0
  · simp [hy]
  have hs' := hs (subset_closure (show y ∈ Function.support χ from hy))
  have hb : |coordA i y| ≤ 1 := (coord_le i y).trans (by
    simpa only [mem_closedBall,dist_zero_right] using hs')
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hn y)]
  exact mul_le_mul (hg _ (scaled_mem ht x hs')) (mul_le_of_le_one_left (hn y) hb)
    (mul_nonneg (abs_nonneg _) (hn y)) hM

private theorem endpoint_bound {χ f : Vec → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ χ) (ht : HasCompactSupport χ)
    (hs : tsupport χ ⊆ closedBall (0 : Vec) 1)
    {x : Vec} {r M : ℝ} (hr : 0 < r) (hb : ∀ z ∈ closedBall x r, |f z| ≤ M) (i : Ax) :
    |∫ y, along (unitA i) f (x + r • y) * χ y ∂volume| ≤
      (M * ∫ y, ‖along (unitA i) χ y‖ ∂volume) / r := by
  have ha : Integrable (along (unitA i) χ) volume :=
    (contDiff_along hc _).continuous.integrable_of_hasCompactSupport (ht.fderiv_apply ℝ _)
  rw [le_div_iff₀ hr,mul_comm,← abs_of_pos hr,← abs_mul]
  rw [abs_of_pos hr,scaled_parts hf hc ht,abs_neg,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.norm.const_mul M)
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ tsupport χ
  · rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _ (scaled_mem (right_mem_Icc.mpr hr.le) x (hs hy)))
      (norm_nonneg _)
  · simp [along,fderiv_of_not_mem_tsupport ℝ hy]

theorem axis_gradient (r : ℝ) (hr : 0 < r) (i : Ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec) (f : Vec → ℝ) (M : ℝ), 0 ≤ M → ContDiff ℝ ∞ f →
      (∀ z ∈ closedBall x r, |f z| ≤ M ∧ |flatLap f z| ≤ M) →
      |along (unitA i) f x| ≤ C * M := by
  obtain ⟨φ,χ,hφ,hχ,hp,hc,hn,hpos,hd⟩ := flat_bump
  have hs : HasCompactSupport φ :=
    (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _) hp
  have ht : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _) hc
  let A := ∫ y, χ y ∂volume
  let D := ∫ y, ‖along (unitA i) χ y‖ ∂volume
  have ha : 0 < A := hpos
  have hd' : 0 ≤ D := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(D / r + A * r) / A,by positivity,?_⟩
  intro x f M hM hf hb
  let F := fun s : ℝ => ∫ y, along (unitA i) f (x + s • y) * χ y ∂volume
  let G := fun t : ℝ => ∫ y, flatLap f (x + t • y) * (coordA i y * χ y) ∂volume
  have hF (t) (_ : t ∈ Icc 0 r) : HasDerivWithinAt F (G t) (Icc 0 r) t :=
    (mean_slope hf hφ hχ hs ht hd x i t).hasDerivWithinAt
  have hG (t) (h : t ∈ Ico 0 r) : ‖G t‖ ≤ M * A :=
    moment_bound (g := flatLap f) (hχ.continuous.integrable_of_hasCompactSupport ht)
      hc hn hM (fun z hz => (hb z hz).2) i (Ico_subset_Icc_self h)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hF hG r (right_mem_Icc.mpr hr.le)
  rw [Real.norm_eq_abs,sub_zero] at hm
  have he : |F r| ≤ M * D / r :=
    endpoint_bound hf hχ ht hc hr (fun z hz => (hb z hz).1) i
  have hz : F 0 = along (unitA i) f x * A := by
    simp only [F,A,zero_smul,add_zero,integral_const_mul]
  have h0 : |F 0| ≤ M * D / r + M * A * r := by
    calc
      |F 0| = |F r - (F r - F 0)| := by rw [sub_sub_cancel]
      _ ≤ |F r| + |F r - F 0| := abs_sub _ _
      _ ≤ _ := add_le_add he hm
  rw [hz,abs_mul,abs_of_pos ha] at h0
  refine le_of_mul_le_mul_right ?_ ha
  exact h0.trans_eq (by field_simp; ring)

end Levi.CP2.ConeMetric
