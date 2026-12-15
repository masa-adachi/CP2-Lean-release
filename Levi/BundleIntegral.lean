import Levi.BundleLocalize
import Levi.BundleMajorant

/-! # Stokes for the combined primitive on the complement, and equation (6.9) -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

variable {g w : P → ℝ}

theorem continuous_integrand (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hg : Continuous g) (hw : ∀ x, SmoothScalarAt w x) :
    ContinuousOn (integrand w (totalXi h K j χ u) (density F (correctedLog h K j χ u)) g) Kᶜ := by
  have hD := density_continuousOn F hk.compact.isClosed (fun _ hx => correctedLog_smooth h hk A hu hx)
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  exact (hc.continuousOn.mul (hD.sub hg.continuousOn)).add (flux_cont h hk A hu hw)

theorem part_limit (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (c : MetricCutoffs K (initial h hk A).rootWeight)
    (hc : Continuous g) (hg : Glued (referenceB h j χ) (referenceB h j χ) g)
    (m : Fin 3) (hw : ∀ x, SmoothScalarAt w x) (hr : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (ht : tsupport w ⊆ (chart m).source) :
    Tendsto (fun l => ∫ x, c.cut l x *
      integrand w (totalXi h K j χ u) (density F (correctedLog h K j χ u)) g x ∂fs) atTop (𝓝 0) := by
  let s := tsupport (w ∘ (chart m).symm)
  have hs : IsCompact s := (affine_compact m ht).isCompact
  refine patch_limit m hk.compact.isClosed c (integrable_majorant h hk A hu)
    (fun _ hx => add_nonneg zero_le_one (liftCost_nn h hk A u hx))
    (continuous_integrand h hk A hu hc hw) (part_smooth h hk A hu hw m)
    (part_div h hk A hu hg hw m) s hs ?_ (patch_majorant h hk A hu m hr s hs)
  intro z hz p q r
  have h0 : w ((chart m).symm z) = 0 := by
    by_contra hn
    exact hz (subset_tsupport (w ∘ (chart m).symm) hn)
  rw [part,show point (rep m z) = (chart m).symm z from point_eq (rep_ne _ _),h0,
    Complex.ofReal_zero,zero_mul]

theorem cutoff_limit (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (c : MetricCutoffs K (initial h hk A).rootWeight)
    (hc : Continuous g) (hg : Glued (referenceB h j χ) (referenceB h j χ) g) :
    Tendsto (fun l => ∫ x, c.cut l x * (density F (correctedLog h K j χ u) x - g x) ∂fs)
      atTop (𝓝 0) := by
  let U := fun m : Fin 3 => (chart m).source
  have hcov : (univ : Set P) ⊆ ⋃ m, U m := fun x _ => mem_iUnion.mpr (chart_cover x)
  obtain ⟨W,hW⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ)
    isClosed_univ U (fun m => (chart m).open_source) hcov
  have hw (m : Fin 3) (x : P) : SmoothScalarAt (W m) x := (W m).contMDiff x
  have hs (x : P) := (finsum_eq_sum_of_fintype (fun m => W m x)).symm.trans
    (W.sum_eq_one (mem_univ x))
  exact sum_limit hk.compact.isClosed c (W := fun m => W m) hw hs
    (fun m => continuous_integrand h hk A hu hc (hw m))
    (fun m => part_limit h hk A hu c hc hg m (hw m) (fun x => ⟨W.nonneg m x,W.le_one m x⟩) (hW m))

theorem equation_6_9 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    (∫ x in Kᶜ, density F (correctedLog h K j χ u) x ∂fs) = 4 * Real.pi^2 * twist d ^ 2 ∧
    (∫ x in Kᶜ, density F (correctedLog h K j χ u) x ∂fs) ≤ 0 := by
  obtain ⟨g,hc,hg,hz,hi⟩ := equation_6_5 h hk A
  obtain ⟨c⟩ := (background h).metric_cutoffs h hk A
  refine ⟨(cut_identity hk.compact.isClosed c hc hz (density_integrable h hk A hu)
    (cutoff_limit h hk A hu c hc hg)).trans hi,integral_nonpos_of_ae ?_⟩
  filter_upwards [ae_restrict_mem hk.compact.isClosed.measurableSet.compl] with y hy
  exact density_nonpos h hk A hu hy

/-- Proposition 2.2 for the homogeneous foliation model. -/
theorem no_witness (h : Presents F B) : ¬ B.atlas.Witness K := by
  intro hk
  obtain ⟨_,_,_,A⟩ := exists_boxPartition hk
  obtain ⟨u,hu⟩ := proposition_4_2 h hk A
  obtain ⟨he,hle⟩ := equation_6_9 h hk A hu
  rw [he] at hle
  exact (not_lt_of_ge hle) (by unfold twist; positivity)

end Levi.CP2.Bundle
