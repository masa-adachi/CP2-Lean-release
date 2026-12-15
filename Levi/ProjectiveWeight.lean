import Levi.ProjectiveCutoffs
import Levi.ProjectivePlaque
import Levi.PlaqueIntegrable

/-!
# The projective cutoff weight near a deleted plaque

The density in a flow box controls the global cutoff weight after
pullback. The corrected potential has the required two derivatives on
the same deleted neighborhood.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ N : Operator}
    {u : P → ℝ} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    {d : ℕ} {F : Form d}

/-- Returning to the projective plane through the inverse chart preserves
the restriction to the complement of the transverse trace. -/
theorem offTrace_symm_tendsto (hk : B.atlas.Saturated K) (hi : x ∈ (B.e i).source) :
    Tendsto (B.e i).symm (𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x)) (𝓝[Kᶜ] x) := by
  have ht := (B.e i).map_source hi
  have hc := ((B.e i).continuousAt_symm ht).tendsto
  rw [(B.e i).left_inv hi] at hc
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((B.e i).open_target.mem_nhds ht)] with z hz hz'
  apply (offTrace_iff hk ((B.e i).map_target hz')).mp
  rw [show B.t i ((B.e i).symm z) = z.2 from congrArg Prod.snd ((B.e i).right_inv hz')]
  exact hz

namespace Background
variable (D : Background B Δ)

theorem upper_weight (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      0 ≤ Real.sqrt (1 + D.E (D.offset K j χ) ((B.e i).symm z)) ∧
      Real.sqrt (1 + D.E (D.offset K j χ) ((B.e i).symm z)) ≤
        C * densityOn (offTrace B K i) z := by
  have hρ : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hρ).inv_tendsto_atTop
  have hr : Tendsto (fun y => (1 + D.E (D.offset K j χ) y) / boxDensity B K i y ^ 2)
      (𝓝[Kᶜ] x) (𝓝 (D.a i x)) := by
    simpa only [add_div,one_div,Pi.inv_apply,Function.comp_apply,zero_add] using
      hz.add (D.length_ratio hk A hx hi)
  have hT := offTrace_symm_tendsto hk.saturated hi
  refine ⟨Real.sqrt (D.a i x + 1),?_⟩
  filter_upwards [hT.eventually (hr.eventually (ge_mem_nhds (lt_add_one _))),
    hT.eventually (hρ.eventually (eventually_gt_atTop 0)),mem_nhdsWithin_of_mem_nhds
      ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))] with z hb hp ht
  have he := Real.sqrt_le_sqrt ((div_le_iff₀ (pow_pos hp 2)).mp hb)
  have ha := add_pos (D.pos i x hi) zero_lt_one
  rw [Real.sqrt_mul ha.le,Real.sqrt_sq hp.le] at he
  have hcoord : boxDensity B K i ((B.e i).symm z) = densityOn (offTrace B K i) z :=
    congrArg (diskDensity (offTrace B K i)) (congrArg Prod.snd ((B.e i).right_inv ht))
  rw [hcoord] at he
  exact ⟨Real.sqrt_nonneg _,he⟩

theorem plaque_regular (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hi : x ∈ (B.e i).source) :
    ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      ContDiffAt ℝ 2 (D.plaqueQ K j χ i u) z := by
  have ho := open_domain (transverse_open_of_witness hk i) (B.e i).open_target
  have hd := D.smooth_plaque (i := i) h hk (disk_lifting hk) A hu Subset.rfl
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))] with z hz ht
  exact hd.contDiffAt (ho.mem_nhds ⟨ht,hz⟩)

end Background
end Levi.CP2
