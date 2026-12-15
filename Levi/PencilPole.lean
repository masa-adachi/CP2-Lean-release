import Levi.PencilGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local control after subtracting the singular part

Near a simple pole the flux is a smooth numerator divided by `w-a`.
The correction of §5 cancels the constant term of the numerator.
Consequently the corrected flux is bounded and its differential grows
at most as an inverse distance, just as required in `SliceBounds`.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex Metric
open scoped ComplexConjugate

variable {a : ℂ} {N F : ℂ → ℂ}

/-- A punctured quotient of a C¹ numerator vanishing at the center.
We differentiate the identity `(w-a) F(w) = N(w)` off the center. -/
theorem vanishing_numerator_bound (hN : ContDiffAt ℝ 1 N a) (h0 : N a = 0)
    (he : F =ᶠ[𝓝[≠] a] fun w => N w / (w-a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[≠] a,
      ‖F w‖ ≤ C ∧ ‖fderiv ℝ F w‖ ≤ C * ‖w-a‖⁻¹ := by
  obtain ⟨B,hB,h⟩ := (hN.differentiableAt le_rfl).isBigO_sub.exists_pos
  let A := ‖fderiv ℝ N a‖ + 1
  have hA : 0 < A := by unfold A; positivity
  have hb : ∀ᶠ w in 𝓝 a, ‖fderiv ℝ N w‖ < A :=
    (hN.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ N a‖ < A by unfold A; linarith))
  let q := fun w => N w / (w-a)
  refine ⟨A+B, add_pos hA hB, ?_⟩
  have hd : ∀ᶠ w in 𝓝 a, DifferentiableAt ℝ N w :=
    (hN.eventually (by simp)).mono fun _ hw => hw.differentiableAt le_rfl
  have hreg : ∀ᶠ w in 𝓝[≠] a, F =ᶠ[𝓝 w] q := by
    filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono
      nhdsWithin_le_nhds] with w hw hh
    filter_upwards [hh, isOpen_compl_singleton.mem_nhds hw] with v hv hv'
    exact hv hv'
  filter_upwards [hreg, self_mem_nhdsWithin, h.bound.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds] with w hw hw' hn hdiff hbw
  have hne := sub_ne_zero.mpr (show w ≠ a from hw')
  have hpos := norm_pos_iff.mpr hne
  have hqw : ‖q w‖ ≤ B := by
    rw [h0, sub_zero] at hn
    rw [show q w = _ from rfl, norm_div, div_le_iff₀ hpos]
    exact hn
  rw [hw.self_of_nhds,hw.fderiv_eq]
  refine ⟨hqw.trans (le_add_of_nonneg_left hA.le),?_⟩
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) w).sub_const a
  have hq : DifferentiableAt ℝ q w := by
    simp only [q,div_eq_mul_inv]
    exact hdiff.mul (hsub.differentiableAt.inv hne)
  have hm : N =ᶠ[𝓝 w] (fun v => (v-a)*q v) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show w ∈ ({a} : Set ℂ)ᶜ from hw')]
      with v hv
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hv)).symm
  have hder : fderiv ℝ N w =
      (w-a) • fderiv ℝ q w + q w • ContinuousLinearMap.id ℝ ℂ :=
    ((hsub.mul hq.hasFDerivAt).congr_of_eventuallyEq hm).fderiv
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm, ← norm_smul,
    eq_sub_of_add_eq hder.symm]
  refine (norm_sub_le _ _).trans (add_le_add hbw.le ?_)
  simpa [norm_smul] using hqw

/-- The principal part added in `correctedFlux` has coefficient `-N a`.
This theorem allows a nonholomorphic C¹ numerator. -/
theorem principalPart_bound (hN : ContDiffAt ℝ 1 N a)
    (he : F =ᶠ[𝓝[≠] a] fun w => N w / (w-a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[≠] a,
      ‖F w + principalPart a (-N a) w‖ ≤ C ∧
      ‖fderiv ℝ (fun v => F v + principalPart a (-N a) v) w‖ ≤ C * ‖w-a‖⁻¹ := by
  let G := fun w => N w - N a + N a * conj (w-a) * (w-a)
  have hs : ContDiffAt ℝ 1 (fun w => w-a) a := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ 1 (fun w => conj (w-a)) a := conjCLE.contDiff.contDiffAt.comp a hs
  have hG : ContDiffAt ℝ 1 G a :=
    (hN.sub contDiffAt_const).add ((contDiffAt_const.mul hc).mul hs)
  apply vanishing_numerator_bound (F := fun v => F v + principalPart a (-N a) v) hG
  · simp [G]
  filter_upwards [he,self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds a zero_lt_one)] with w hw hw' hi
  have hne := sub_ne_zero.mpr (show w ≠ a from hw')
  rw [hw,principalPart,poleKernel,if_pos (mem_ball.mp hi)]
  unfold G
  field_simp
  ring


/-- For the Green flux the correction coefficient is determined by
the two limits in §4. Locally `N` is the smooth extension of `(w-a) r`. -/
theorem flux_pole_bound {r rbar : ℂ → ℂ} {d c : ℂ}
    (hN : ContDiffAt ℝ 1 N a) (hb : ContDiffAt ℝ 1 rbar a)
    (he : r =ᶠ[𝓝[≠] a] fun w => N w / (w-a))
    (hd : Tendsto (fun w => (w-a) * r w) (𝓝[≠] a) (𝓝 (-d)))
    (hc : Tendsto rbar (𝓝[≠] a) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[≠] a,
      ‖r w * conj (rbar w) + principalPart a (d * conj c) w‖ ≤ C ∧
      ‖fderiv ℝ (fun v => r v * conj (rbar v) + principalPart a (d * conj c) v) w‖ ≤
        C * ‖w-a‖⁻¹ := by
  have ht : Tendsto N (𝓝[≠] a) (𝓝 (-d)) := by
    refine hd.congr' ?_
    filter_upwards [he,self_mem_nhdsWithin] with w hw hw'
    rw [hw,mul_div_cancel₀ _ (sub_ne_zero.mpr hw')]
  have h0 := tendsto_nhds_unique hN.continuousAt.continuousWithinAt.tendsto ht
  have h1 := tendsto_nhds_unique hb.continuousAt.continuousWithinAt.tendsto hc
  let M := fun w => N w * conj (rbar w)
  have hM : ContDiffAt ℝ 1 M a := hN.mul (conjCLE.contDiff.contDiffAt.comp a hb)
  have hm : -M a = d * conj c := by simp [M,h0,h1]
  rw [← hm]
  apply principalPart_bound (F := fun w => r w * conj (rbar w)) hM
  filter_upwards [he] with w hw
  rw [hw,div_mul_eq_mul_div]

end Levi.ConePencil
