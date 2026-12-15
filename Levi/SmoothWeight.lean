import Levi.TransverseTheorem
import Levi.ProjectiveCutoffs

/-!
# A smooth exhaustion weight and cutoffs without background data

The weight is the sum of localized squares of the disk density plus
one. There is no metric on the normal bundle in these statements.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {n : ℕ}
    {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d}

theorem Presents.smooth_density (h : Presents F B) (hk : B.atlas.Witness K)
    {x : P} {i : I} (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    SmoothScalarAt (boxDensity B K i) x := by
  have ht := (offTrace_iff hk.saturated hi).mpr hx
  have hg := (curvature_3_2 hk ht).2.1
  apply h.smooth_pull hi (f := diskDensity (offTrace B K i))
  refine (Real.contDiff_exp.contDiffAt.comp _ hg).congr_of_eventuallyEq ?_
  filter_upwards [(transverse_open_of_witness hk i).mem_nhds ht] with t ht'
  exact (Real.exp_log (curvature_3_2 hk ht').1).symm

theorem BoxPartition.smooth_envelope (A : BoxPartition B K j χ) (h : Presents F B)
    (hk : B.atlas.Witness K) (x : P) (hx : x ∈ Kᶜ) :
    SmoothScalarAt (envelope B K j χ) x := by
  have hh : SmoothScalarAt (BoxPartition.average χ
      (fun l y => (boxDensity B K (j l) y)^2)) x := by
    refine A.smooth_average (fun l y hy => ?_) x hx
    have hs := h.smooth_density hk hy.1 hy.2
    simp_rw [pow_two]
    exact hs.mul hs
  exact (contMDiffAt_const (c := (1:ℝ))).add hh

theorem BoxPartition.cutoffs (A : BoxPartition B K j χ) (h : Presents F B)
    (hk : B.atlas.Witness K) :
    Nonempty (MetricCutoffs K (fun y => Real.sqrt (envelope B K j χ y))) := by
  let W := envelope B K j χ
  have hl (x : P) (hx : x ∈ K) (i : I) (hi : x ∈ (B.e i).source) :
      ∃ a > 0, ∀ᶠ y in 𝓝[Kᶜ] x, a * boxDensity B K i y ^ 2 ≤ W y - 1 := by
    obtain ⟨a,ha,ht⟩ := A.envelope_ratio hk hx hi
    have hρ : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
    have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hρ).inv_tendsto_atTop
    refine ⟨_,half_pos ha,lower_of_density_limit (f := fun y => W y - 1) ha hk hx hi ?_⟩
    simpa only [W,sub_div,one_div,Pi.inv_apply,Function.comp_apply,sub_zero] using ht.sub hz
  obtain ⟨C,hC,hb⟩ := h.global_control (E := fun y => W y - 1) hk
    (fun y => sub_nonneg.mpr (A.envelope_ge_one y)) hl
  apply metric_cutoffs hk.compact.isClosed hk.nonempty hC
  intro y hy
  simpa only [add_sub_cancel,W,add_sub_cancel_left,add_sub_cancel_right,add_sub_assoc,
    add_comm (1:ℝ),sub_add_cancel] using hb y hy

theorem Presents.smooth_weight_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧
      ∃ W : P → ℝ, (∀ x ∈ Kᶜ, SmoothScalarAt W x) ∧ (∀ y, 1 ≤ W y) ∧
        Tendsto W (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
        (∀ x ∈ K, ∀ i, x ∈ (B.e i).source →
          ∃ a > 0, Tendsto (fun y => W y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 a)) ∧
        (∫⁻ y in Kᶜ, ENNReal.ofReal (W y) ∂fs) = ⊤ ∧
        Nonempty (MetricCutoffs K (fun y => Real.sqrt (W y))) := by
  obtain ⟨K,hsub,hk⟩ := h.witness_of_leaf hp miss
  obtain ⟨n,j,χ,A⟩ := exists_boxPartition hk
  exact ⟨K,hsub,hk,envelope B K j χ,A.smooth_envelope h hk,A.envelope_ge_one,
    A.envelope_growth hk,fun _ hx _ hi => A.envelope_ratio hk hx hi,
    A.envelope_mass h hk,A.cutoffs h hk⟩

end Levi.CP2
