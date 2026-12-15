import Levi.LocalGluing

/-!
# Logarithmic densities relative to a local frame

Subtracting the log length of the frame turns the change in the logarithmic
density into the intrinsic overlap error. Exponentiation then gives the
local factor in the squared length.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Metric Levi.FlowBox Levi.Transverse

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I}

def frameLog (B : Boxes P I) (K : Set P) (b : I → P → ℝ) (i : I) (y : P) :=
  Real.log (boxDensity B K i y) - b i y

theorem boxDensity_pos (hk : B.atlas.Witness K)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) : 0 < boxDensity B K i x := by
  have hn : (1:ℂ) ∉ offTrace B K i := fun h => by simpa [mem_ball] using h.1
  have hb : offTrace B K i ⊆ ball (1:ℂ) 2 := by
    intro z hz
    have h : dist z 0 < 1 := hz.1
    apply mem_ball.mpr
    refine (dist_triangle z 0 1).trans_lt ?_
    simpa using (show dist z 0 + 1 < 2 by linarith)
  exact diskDensity_pos hn hb ((transverse_open_of_witness hk i).mem_nhds
    ((offTrace_iff hk.saturated hi).mpr hx))

theorem Transition.frame_change (A : Transition B K i j x)
    (hk : B.atlas.Witness K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source)
    {b : I → P → ℝ} (hb : ∀ᶠ y in 𝓝 x, b i y = b j y + Real.log ‖deriv A.G (B.t i y)‖) :
    ∀ᶠ y in 𝓝[Kᶜ] x, frameLog B K b j y - frameLog B K b i y = A.logRatio (B.t i y) := by
  have hc : ContinuousAt (B.t i) x := ((B.e i).continuousAt hi).snd
  filter_upwards [eventually_mem_nhdsWithin,hb.filter_mono nhdsWithin_le_nhds,
    A.coord.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds ((B.e i).open_source.mem_nhds hi),
    mem_nhdsWithin_of_mem_nhds ((B.e j).open_source.mem_nhds hj),
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (A.openU.mem_nhds A.atU))]
    with y hy hb' hy' hi' hj' hu
  have hi₀ := (boxDensity_pos hk hi' hy).ne'
  have hj₀ := (boxDensity_pos hk hj' hy).ne'
  have hd := norm_ne_zero_iff.mpr (A.nonzero _ hu)
  rw [frameLog,frameLog,hb',Transition.logRatio,← hy']
  change _ = Real.log (boxDensity B K j y * ‖deriv A.G (B.t i y)‖ / boxDensity B K i y)
  rw [Real.log_div (mul_ne_zero hj₀ hd) hi₀,Real.log_mul hj₀ hd]
  ring

theorem frame_length {a b L v ρ : ℝ} (hp : 0 < ρ) (h : L = Real.log ρ - b + v) :
    (a * Real.exp (2 * b)) * Real.exp (2 * L) = a * ρ ^ 2 * Real.exp (2 * v) := by
  have he : 2 * b + 2 * L = (Real.log ρ + Real.log ρ) + 2 * v := by rw [h]; ring
  rw [mul_assoc,← Real.exp_add,he,Real.exp_add,Real.exp_add,Real.exp_log hp]
  ring

end Levi.CP2
