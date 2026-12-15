import Levi.BundleXi
import Levi.BoxMetric
import Levi.BoxCutoffs

/-!
# Uniform control of the slopes of projective cutoffs

The projector chart is locally Lipschitz for the ambient matrix distance.
A finite subcover gives a bound on each compact part of the affine chart
which is independent of the cutoff and its chosen neighborhood.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology MeasureTheory
open scoped NNReal

theorem chart_lipschitz (m : Fin 3) : LocallyLipschitz (⇑(chart m).symm) :=
  chart_symm_lip m

theorem chart_slope (m : Fin 3) (s : Set PlanePair) (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, ∀ (f : P → ℝ) (A : ℝ≥0) (U : Set P),
      U ∈ 𝓝 ((chart m).symm z) → LipschitzOnWith A f U →
        ‖fderiv ℝ (f ∘ (chart m).symm) z‖ ≤ C * (A : ℝ) := by
  choose K V hV hK using chart_lipschitz m
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (fun x => interior (V x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hV x)⟩)
  refine ⟨∑ x ∈ t, (K x : ℝ),Finset.sum_nonneg (fun x _ => (K x).coe_nonneg),?_⟩
  intro z hz f A U hU hf
  obtain ⟨x,hx,hzV⟩ := mem_iUnion₂.mp (ht hz)
  have hW : V x ∩ (chart m).symm ⁻¹' U ∈ 𝓝 z :=
    inter_mem (mem_interior_iff_mem_nhds.mp hzV)
      ((chart_lipschitz m).continuous.continuousAt.preimage_mem_nhds hU)
  have hcomp : LipschitzOnWith (A * K x) (f ∘ (chart m).symm)
      (V x ∩ (chart m).symm ⁻¹' U) :=
    hf.comp ((hK x).mono inter_subset_left) (fun _ hy => hy.2)
  apply (norm_fderiv_le_of_lipschitzOn ℝ hW hcomp).trans
  rw [NNReal.coe_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun y => (K y : ℝ)) (fun y _ => (K y).coe_nonneg) hx) A.coe_nonneg

theorem diff_ae {f : PlanePair → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂(volume : Measure PlanePair), DifferentiableAt ℝ f x := by
  letI : Measure.IsAddHaarMeasure (volume : Measure PlanePair) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact Levi.Transverse.Plaque.locallyLipschitz_ae_diff hf

end Levi.CP2.Bundle
