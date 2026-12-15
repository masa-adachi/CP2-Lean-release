import Levi.ConeJets
import Levi.ChartMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Vanishing of the gradient on a level set

The absolute value of a smooth real function is locally Lipschitz.
Where the absolute value is differentiable at a zero, both the
absolute value and its difference with the function attain a minimum.
Subtracting the two zero derivatives gives the desired result. This
argument works even when the zero set has positive measure.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology MeasureTheory Levi.Reference
open scoped ContDiff

private theorem ae_norm_diff {V : Set PlanePair} {g : PlanePair → ℝ} (ho : IsOpen V)
    (hg : ∀ z ∈ V, ContDiffAt ℝ ∞ g z) :
    ∀ᵐ z ∂volume, z ∈ V → DifferentiableAt ℝ (fun w => ‖g w‖) z := by
  letI : (volume : Measure PlanePair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  choose K W hw hL using fun z : V =>
    ((hg z z.property).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  let B := fun z : V => interior (W z) ∩ V
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable B
    (fun _ => isOpen_interior.inter ho)
  have h : ∀ᵐ z ∂volume, ∀ a ∈ T, z ∈ B a → DifferentiableAt ℝ (fun w => ‖g w‖) z := by
    apply (ae_ball_iff hT).mpr
    intro a _
    have hu := lipschitzWith_one_norm.comp_lipschitzOnWith (hL a)
    filter_upwards [hu.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hza
    have hm : W a ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hza.1
    exact (hz (mem_of_mem_nhds hm)).differentiableAt hm
  filter_upwards [h] with z hz hzv
  have hm : z ∈ ⋃ a ∈ T, B a := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨z,hzv⟩,mem_interior_iff_mem_nhds.mpr (hw ⟨z,hzv⟩),hzv⟩
  obtain ⟨a,ha,hza⟩ := mem_iUnion₂.mp hm
  exact hz a ha hza

theorem fderiv_zero_ae {V : Set PlanePair} {g : PlanePair → ℝ} (ho : IsOpen V)
    (hg : ∀ z ∈ V, ContDiffAt ℝ ∞ g z) :
    ∀ᵐ z ∂volume, z ∈ V → g z = 0 → fderiv ℝ g z = 0 := by
  filter_upwards [ae_norm_diff ho hg] with z hz hzv h₀
  have h₁ : IsLocalMin (fun w => ‖g w‖) z :=
    Eventually.of_forall fun w => by dsimp only; rw [h₀,norm_zero]; exact norm_nonneg _
  have h₂ : IsLocalMin (fun w => ‖g w‖ - g w) z :=
    Eventually.of_forall fun w => by
      dsimp only
      rw [h₀,norm_zero,sub_zero,Real.norm_eq_abs]
      exact sub_nonneg.mpr (le_abs_self _)
  have h := h₂.fderiv_eq_zero
  rw [fderiv_sub (hz hzv) ((hg z hzv).differentiableAt (by simp)),h₁.fderiv_eq_zero,
    zero_sub,neg_eq_zero] at h
  exact h

private theorem grad_zero_of_affine {f : P → ℝ} {z : PlanePair}
    (hf : DifferentiableAt ℝ (f ∘ (chart 0).symm) z)
    (hd : fderiv ℝ (f ∘ (chart 0).symm) z = 0) :
    grad f ((chart 0).symm z) = 0 := by
  let v := liftP ((chart 0).symm z)
  have hv : v ≠ 0 := liftP_ne _
  have hi : point v ∈ (chart 0).source := by
    rw [show point v = (chart 0).symm z from point_liftP _]
    exact (chart 0).map_target (mem_univ z)
  have he (j : Fin 3) : fderiv ℝ (line f v j) 0 = 0 := by
    have hz : line (chart 0) v j 0 = z := by
      rw [line_zero,show point v = (chart 0).symm z from point_liftP _]
      exact (chart 0).right_inv (mem_univ z)
    have hh := hf.hasFDerivAt
    rw [hd,← hz] at hh
    rw [(line_chart_germ hv hi j).fderiv_eq,
      (hh.comp 0 ((chart_line_smooth hv hi j).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  change Real.sqrt (gradSqAt f v) = 0
  simp [gradSqAt,dirSq,he]

/-- The gradient is zero almost everywhere on the level set of a smooth scalar. -/
theorem grad_zero_ae {U : Set P} {f : P → ℝ} (ho : IsOpen U)
    (hf : ∀ x ∈ U, SmoothScalarAt f x) :
    ∀ᵐ x ∂Levi.Reference.fs, x ∈ U → f x = 0 → grad f x = 0 := by
  let V := (chart 0).symm ⁻¹' U
  have hv : IsOpen V := ho.preimage (chart_symm_cont 0)
  have hs (z : PlanePair) (hz : z ∈ V) :
      ContDiffAt ℝ ∞ (f ∘ (chart 0).symm) z := by
    have hp (w : PlanePair) : point (rep 0 w) = (chart 0).symm w := point_eq (rep_ne _ _)
    have hh := smooth_lift (rep_ne 0 z) (f := f) (by rw [hp]; exact hf _ hz)
    apply (hh.comp z ((rep_analytic 0 z).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun w => congrArg f (hp w).symm
  have ha : ∀ᵐ z ∂volume, (chart 0).symm z ∈ U → f ((chart 0).symm z) = 0 →
      grad f ((chart 0).symm z) = 0 := by
    filter_upwards [fderiv_zero_ae hv hs] with z hz hzu hz₀
    exact grad_zero_of_affine ((hs z hzu).differentiableAt (by simp)) (hz hzu hz₀)
  rw [fs,(affine_continuous.measurable.measurableEmbedding affine_injective).ae_map_iff]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  simpa only [chart_pack] using pack_preserving.quasiMeasurePreserving.ae ha

end Levi.CP2.ConeMetric
