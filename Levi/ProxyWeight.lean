import Levi.BoxPartition
import Levi.Gluing

/-!
# A continuous weight from the transverse densities

The sum of squared box densities with smooth weights diverges at the
trace. This uses the extremal definition of the disk density and does
not require a choice of metric on a line bundle or holomorphic lifts.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse

variable {I : Type*} {B : Boxes P I} {K : Set P} {n : ℕ}
  {j : Fin n → I} {χ : Fin n → P → ℝ}

def envelope (B : Boxes P I) (K : Set P) (j : Fin n → I)
    (χ : Fin n → P → ℝ) (y : P) : ℝ :=
  1 + ∑ l, χ l y * (boxDensity B K (j l) y) ^ 2

theorem boxDensity_continuousAt (hk : B.atlas.Witness K)
    {i : I} {x : P} (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    ContinuousAt (boxDensity B K i) x := by
  have hn : (1:ℂ) ∉ offTrace B K i := fun h => by simpa [mem_ball] using h.1
  have hb : offTrace B K i ⊆ ball (1:ℂ) 2 := by
    intro z hz
    have h : dist z 0 < 1 := hz.1
    apply mem_ball.mpr
    refine (dist_triangle z 0 1).trans_lt ?_
    simpa using (show dist z 0 + 1 < 2 by linarith)
  have ho := transverse_open_of_witness hk i
  have ht : ContinuousAt (B.t i) x := ((B.e i).continuousAt hi).snd
  exact ((diskDensity_continuousOn ho hn hb).continuousAt
    (ho.mem_nhds ((offTrace_iff hk.saturated hi).mpr hx))).comp ht

namespace BoxPartition
variable (A : BoxPartition B K j χ)
include A

theorem envelope_continuous (hk : B.atlas.Witness K) :
    ContinuousOn (envelope B K j χ) Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.add
  apply tendsto_finset_sum (f := fun l y => χ l y * boxDensity B K (j l) y ^ 2)
  intro l _
  by_cases hl : x ∈ tsupport (χ l)
  · exact (A.smooth l x).continuousAt.mul ((boxDensity_continuousAt hk (A.sub l hl) hx).pow 2)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hl] with y hy
    simp [hy]

theorem envelope_ge_one (y : P) : 1 ≤ envelope B K j χ y :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ =>
    mul_nonneg (A.range l y).1 (sq_nonneg _)))

theorem le_envelope (l : Fin n) (y : P) :
    χ l y * boxDensity B K (j l) y ^ 2 ≤ envelope B K j χ y := by
  unfold envelope
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun k => χ k y * boxDensity B K (j k) y ^ 2)
    (fun k _ => mul_nonneg (A.range k y).1 (sq_nonneg _)) (Finset.mem_univ l)

theorem positive_weight {x : P} (hx : x ∈ K) :
    ∃ l, x ∈ (B.e (j l)).source ∧ 0 < χ l x := by
  have hs : ∑ l, χ l x = 1 := (eventually_nhdsSet_iff_forall.mp A.sum x hx).self_of_nhds
  obtain ⟨l,hl⟩ : ∃ l, 0 < χ l x := by
    by_contra! h
    have hn : (∑ l, χ l x) ≤ 0 := Finset.sum_nonpos (fun l _ => h l)
    linarith only [hn,hs]
  exact ⟨l,A.sub l (subset_tsupport _ (Function.mem_support.mpr hl.ne')),hl⟩

theorem envelope_growth (hk : B.atlas.Witness K) :
    Tendsto (envelope B K j χ) (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop := by
  apply along_set
  intro x hx
  obtain ⟨l,hi,hl⟩ := A.positive_weight hx
  have hd : Tendsto (boxDensity B K (j l)) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  exact tendsto_atTop_mono (A.le_envelope l)
    (Tendsto.pos_mul_atTop hl (A.smooth l x).continuousAt.continuousWithinAt
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hd))

end BoxPartition
end Levi.CP2
