import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Algebra.Support

/-!
# Stokes for locally Lipschitz compactly supported functions

On the compact support we have a finite cover by Lipschitz neighborhoods.
A Lebesgue number handles nearby pairs. For distant pairs boundedness
suffices. This lets us use the difference-quotient integration theorem
in Rademacher's theorem with one factor constant.
-/

namespace Levi
open Filter MeasureTheory Set Metric Function
open scoped NNReal Topology

theorem lipschitz_of_compact {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    {f : X → F}
    (hl : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by
  classical
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hl.continuous
  choose k U hU h using hl
  let W := fun x => interior (U x)
  have ho : ∀ x, IsOpen (W x) := fun _ => isOpen_interior
  have hs : tsupport f ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hU x)⟩
  obtain ⟨s,hcov⟩ := hc.isCompact.elim_finite_subcover W ho hs
  have hs' : tsupport f ⊆ ⋃ x : s, W x.val := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric hc.isCompact (fun y : s => ho y.val) hs'
  let K := max (s.sup k) (2 * M / δ).toNNReal
  have near (x y : X) (hx : x ∈ tsupport f) (hd : dist x y < δ) :
      dist (f x) (f y) ≤ K * dist x y := by
    obtain ⟨i,hi⟩ := hball x hx
    have hin : ball x δ ⊆ U i.val := hi.trans interior_subset
    have hk : k i.val ≤ K := (Finset.le_sup i.property).trans (le_max_left _ _)
    exact ((h i.val).dist_le_mul _ (hin (mem_ball_self hδ)) _ (hin (mem_ball'.mpr hd))).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hk) dist_nonneg)
  refine ⟨K,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  by_cases hd : dist x y < δ
  · by_cases hx : x ∈ tsupport f
    · exact near x y hx hd
    by_cases hy : y ∈ tsupport f
    · simpa only [dist_comm] using near y x hy (by rwa [dist_comm])
    have hx' : f x = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    have hy' : f y = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
    rw [hx',hy',dist_self]
    exact mul_nonneg K.coe_nonneg dist_nonneg
  · have hK : 2 * M / δ ≤ K := (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.mpr (le_max_right _ _))
    exact (dist_le_norm_add_norm _ _).trans
      ((show ‖f x‖ + ‖f y‖ ≤ 2 * M by linarith only [hM x,hM y]).trans
        (((div_le_iff₀ hδ).mp hK).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hd) K.coe_nonneg)))

/-- The integral of a directional derivative is zero even though the
compactly supported factor is not differentiable everywhere. -/
theorem integral_lip_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {f : X → ℝ}
    (hl : LocallyLipschitz f) (hc : HasCompactSupport f) (v : X) :
    Integrable (fun x => fderiv ℝ f x v) μ ∧ (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  obtain ⟨K,hK⟩ := lipschitz_of_compact hl hc
  have he : (fun x => lineDeriv ℝ f x v) =ᵐ[μ] (fun x => fderiv ℝ f x v) := by
    filter_upwards [hK.ae_differentiableAt (μ := μ)] with x hx
    exact hx.lineDeriv_eq_fderiv
  constructor
  · have hs : support (fun x => fderiv ℝ f x v) ⊆ tsupport f := by
      intro x hx
      apply support_fderiv_subset ℝ
      intro hz
      exact hx (by simp [hz])
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    exact ((hK.locallyIntegrable_lineDeriv (μ := μ) v).integrableOn_isCompact
      hc.isCompact).congr (ae_restrict_of_ae he)
  · rw [← integral_congr_ae he]
    have h0 := (LipschitzWith.const (α := X) (1:ℝ)).integral_lineDeriv_mul_eq
      (μ := μ) hK hc (-v)
    have hz : ∀ x : X, lineDeriv ℝ (fun _ => (1:ℝ)) x (-v) = 0 := fun _ => by
      simp [lineDeriv]
    simpa only [hz,zero_mul,integral_zero,neg_neg,mul_one] using h0.symm

end Levi
