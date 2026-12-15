import Levi.ManuscriptGluing
import Levi.CoveringDisks

/-!
# Separating the zeroth-order estimates from uniformization

The global density grows and has infinite mass even before the disk
lifting condition has been used. The differential estimates need more.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ : Operator}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d}

local notation "𝔻" => ball (0 : ℂ) 1

/-- This older sufficient hypothesis imposes a covering over the full target.
For disconnected targets use disk lifting or coverings of individual components. -/
def CoveredTransversals (B : Boxes P I) (K : Set P) : Prop :=
  ∀ i, ∀ z ∈ offTrace B K i, ∃ π : ℂ → ℂ, ∃ h : DiskAt (offTrace B K i) z π,
    (∀ w ∈ 𝔻, deriv π w ≠ 0) ∧
    IsCoveringMap (fun w : ↥𝔻 => (⟨π w,h.image w.property⟩ : ↥(offTrace B K i)))

theorem CoveredTransversals.lifting (hc : CoveredTransversals B K) : DiskLifting B K := by
  intro i z hz
  obtain ⟨π,hp,hn,ht⟩ := hc i z hz
  exact hp.uniformized_of_covering hn ht

theorem lower_of_density_limit {a : ℝ} {f : P → ℝ} (ha : 0 < a) (hk : B.atlas.Witness K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source)
    (ht : Tendsto (fun y => f y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 a)) :
    ∀ᶠ y in 𝓝[Kᶜ] x, a / 2 * boxDensity B K i y ^ 2 ≤ f y := by
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self ha)),
    (offTrace_density_top hk hx hi).eventually (eventually_gt_atTop 0)] with y he hy
  exact ((lt_div_iff₀ (pow_pos hy 2)).mp he).le

namespace Background
variable (D : Background B Δ)

theorem error_zero (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (D.localError K j χ i) (𝓝[Kᶜ] x) (𝓝 0) := by
  have ht : Tendsto (fun y => D.offset K j χ y - frameLog B K D.b i y)
      (𝓝[Kᶜ] x) (𝓝 0) := by
    apply A.tendsto_average_sub hx
    intro l hj
    obtain ⟨T⟩ := transition_exists hk.saturated hi hj
    exact (T.log_zero hk hx hi hj).congr' ((T.frame_change hk hi hj (D.log_change T hi hj)).mono (fun _ e => e.symm))
  apply ht.congr
  intro y
  simp only [localError,errorLog,frameLog]
  ring

/-- In particular, the ratio has a positive finite limit at every point
of K in the base box. -/
theorem length_ratio (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => D.E (D.offset K j χ) y / boxDensity B K i y ^ 2)
      (𝓝[Kᶜ] x) (𝓝 (D.a i x)) := by
  have ht := ((D.cont_a i x hi).continuousWithinAt (s := Kᶜ) |>.tendsto).mul
    (((D.error_zero hk A hx hi).const_mul 2).rexp)
  simp only [mul_zero,Real.exp_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((B.e i).open_source.mem_nhds hi)] with y hy hyi
  have hp := boxDensity_pos hk hyi hy
  have he : D.offset K j χ y = Real.log (boxDensity B K i y) - D.b i y + D.localError K j χ i y := by
    unfold localError errorLog
    ring
  rw [E,D.mass_eq i _ hyi,frame_length hp he]
  field_simp
  ring

theorem length_growth (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    Tendsto (D.E (D.offset K j χ)) (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop := by
  apply along_set
  intro y hy
  obtain ⟨l,hy'⟩ := hk.regular hy
  have hp := D.pos l y hy'
  have ht := offTrace_density_top hk hy hy'
  exact tendsto_atTop_mono' _ (lower_of_density_limit hp hk hy hy' (D.length_ratio hk A hy hy'))
    (Tendsto.const_mul_atTop (half_pos hp) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))

theorem length_not_integrable (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) : ¬ IntegrableOn (D.E (D.offset K j χ)) Kᶜ fs := by
  apply source_not_integrable hk
  rintro l _ ⟨y,⟨hy',hy⟩,rfl⟩
  have hp := D.pos l y hy'
  exact h.sourceBox_of_local hk hy' ⟨_,half_pos hp,eventually_inf_principal.mp
    (lower_of_density_limit hp hk hy hy' (D.length_ratio hk A hy hy'))⟩

end Background
end Levi.CP2
