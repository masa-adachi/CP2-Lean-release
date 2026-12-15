import Levi.LengthLimit

/-!
# Comparison of uncorrected densities pulled back to a common point
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse
variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I}

theorem Transition.density_ratio (T : Transition B K i j x) (hk : B.atlas.Witness K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    Tendsto (fun y => boxDensity B K j y / boxDensity B K i y)
      (𝓝[Kᶜ] x) (𝓝 (1 / ‖deriv T.G (B.t i x)‖)) := by
  have hd : ContinuousAt (fun y => ‖deriv T.G (B.t i y)‖) x :=
    ((T.hol _ T.atU).deriv.continuousAt.norm).comp
      (show ContinuousAt (B.t i) x from ((B.e i).continuousAt hi).snd)
  have ht := (T.log_zero hk hx hi hj).rexp.div
    (hd.continuousWithinAt (s := Kᶜ) |>.tendsto) (norm_ne_zero_iff.mpr (T.nonzero _ T.atU))
  rw [Real.exp_zero] at ht
  apply ht.congr'
  have hc : ContinuousAt (B.t i) x := ((B.e i).continuousAt hi).snd
  filter_upwards [eventually_mem_nhdsWithin,T.coord.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds ((B.e i).open_source.mem_nhds hi),
    mem_nhdsWithin_of_mem_nhds ((B.e j).open_source.mem_nhds hj),
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (T.openU.mem_nhds T.atU))]
    with y hy he hi' hj' hu
  have hn := norm_pos_iff.mpr (T.nonzero _ hu)
  have hp := boxDensity_pos hk hi' hy
  have hq := boxDensity_pos hk hj' hy
  change Real.exp (T.logRatio (B.t i y)) / ‖deriv T.G (B.t i y)‖ = boxDensity B K j y / boxDensity B K i y
  rw [Transition.logRatio,← he]
  change Real.exp (Real.log (boxDensity B K j y * ‖deriv T.G (B.t i y)‖ / boxDensity B K i y)) /
    ‖deriv T.G (B.t i y)‖ = _
  rw [Real.exp_log (by positivity)]
  field_simp
  ring

theorem weight_ratio {w : P → ℝ} (hk : B.atlas.Witness K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) (hw : ContinuousAt w x)
    (hs : tsupport w ⊆ (B.e j).source) (hn : 0 ≤ w x) :
    ∃ a : ℝ, 0 ≤ a ∧ (0 < w x → 0 < a) ∧
      Tendsto (fun y => w y * boxDensity B K j y ^ 2 / boxDensity B K i y ^ 2)
        (𝓝[Kᶜ] x) (𝓝 a) := by
  by_cases h : x ∈ tsupport w
  · obtain ⟨T⟩ := transition_exists hk.saturated hi (hs h)
    have hp := norm_pos_iff.mpr (T.nonzero _ T.atU)
    refine ⟨w x * (1 / ‖deriv T.G (B.t i x)‖) ^ 2,by positivity,fun hw' => by positivity,?_⟩
    have ht := (hw.continuousWithinAt (s := Kᶜ) |>.tendsto).mul
      ((T.density_ratio hk hx hi (hs h)).pow 2)
    simpa only [div_pow,← mul_div_assoc] using ht
  · have he := not_mem_tsupport_iff_eventuallyEq.mp h
    refine ⟨0,le_rfl,fun hg => False.elim (ne_of_gt hg he.self_of_nhds),?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    simp [hy]
end Levi.CP2
