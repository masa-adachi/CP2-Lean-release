import Levi.RatioWeights
import Levi.ProxyWeight

/-!
# A global weight on the complement, independent of uniformization

The sum here is a comparison weight, not the curvature or the squared
length of the reference metric. It works directly with the disk extremal
function. Both the growth and the divergence of its integral are conclusions.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {n : ℕ}
    {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d}

namespace BoxPartition
variable (A : BoxPartition B K j χ)
include A

theorem envelope_ratio (hk : B.atlas.Witness K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∃ a > 0, Tendsto (fun y => envelope B K j χ y / boxDensity B K i y ^ 2)
      (𝓝[Kᶜ] x) (𝓝 a) := by
  choose a ha hp ht using fun l => weight_ratio hk hx hi (A.smooth l x).continuousAt
    (A.sub l) (A.range l x).1
  obtain ⟨l,_,hl⟩ := A.positive_weight hx
  have hpos : 0 < ∑ k, a k :=
    (hp l hl).trans_le (Finset.single_le_sum (f := a) (fun k _ => ha k) (Finset.mem_univ l))
  have hρ : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hρ).inv_tendsto_atTop
  have hs := hz.add (tendsto_finset_sum Finset.univ fun k _ => ht k)
  refine ⟨_,hpos,?_⟩
  simpa only [envelope,add_div,Finset.sum_div,one_div,Pi.inv_apply,
    Function.comp_apply,zero_add] using hs

theorem envelope_mass (h : Presents F B) (hk : B.atlas.Witness K) :
    (∫⁻ y in Kᶜ, ENNReal.ofReal (envelope B K j χ y) ∂fs) = ⊤ := by
  by_contra hn
  apply source_not_integrable (Q := envelope B K j χ) hk
  · rintro l _ ⟨y,⟨hy,hK⟩,rfl⟩
    obtain ⟨a,ha,ht⟩ := A.envelope_ratio hk hK hy
    exact h.sourceBox_of_local hk hy
      ⟨_,half_pos ha,eventually_inf_principal.mp (lower_of_density_limit ha hk hK hy ht)⟩
  · refine ⟨(A.envelope_continuous hk).aestronglyMeasurable
      hk.compact.isClosed.measurableSet.compl,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := envelope B K j χ)
      (Eventually.of_forall fun y => zero_le_one.trans (A.envelope_ge_one y))]
    exact lt_top_iff_ne_top.mpr hn

end BoxPartition

/-- A consequence for arbitrary presented foliations. No background,
disk covering, comparison, or global PDE hypothesis is used. -/
theorem Presents.weight_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧
      ∃ W : P → ℝ, ContinuousOn W Kᶜ ∧ (∀ y, 1 ≤ W y) ∧
        Tendsto W (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
        (∀ x ∈ K, ∀ i, x ∈ (B.e i).source →
          ∃ a > 0, Tendsto (fun y => W y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 a)) ∧
        (∫⁻ y in Kᶜ, ENNReal.ofReal (W y) ∂fs) = ⊤ := by
  obtain ⟨K,hsub,hk⟩ := h.witness_of_leaf hp miss
  obtain ⟨n,j,χ,A⟩ := exists_boxPartition hk
  exact ⟨K,hsub,hk,envelope B K j χ,A.envelope_continuous hk,A.envelope_ge_one,
    A.envelope_growth hk,fun _ hx _ hi => A.envelope_ratio hk hx hi,A.envelope_mass h hk⟩

end Levi.CP2
