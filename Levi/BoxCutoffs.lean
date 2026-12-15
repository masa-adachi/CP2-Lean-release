import Levi.CompleteCutoff
import Levi.PlaqueLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Transverse cutoffs in the product coordinates of Proposition 5.2

A Lipschitz estimate on a neighborhood of a transverse point controls
the full product derivative, with the same constant. Only the product
of the transverse cutoff with the outer cutoff needs compact support.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Filter Set Topology MeasureTheory Function
open scoped NNReal

/-- Rademacher's theorem for locally Lipschitz real-valued functions. -/
theorem locallyLipschitz_ae_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddHaarMeasure] {f : X → ℝ} (h : LocallyLipschitz f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
  choose K U hu hl using h
  obtain ⟨J,hj,hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  letI : Countable J := hj.to_subtype
  have ha : ∀ᵐ x ∂μ, ∀ j : J, x ∈ U j → DifferentiableWithinAt ℝ f (U j) x :=
    ae_all_iff.mpr fun j => (hl j).ae_differentiableWithinAt_of_mem
  filter_upwards [ha] with x hx
  obtain ⟨j,hJ,hxU⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  exact (hx ⟨j,hJ⟩ (interior_subset hxU)).differentiableAt (mem_interior_iff_mem_nhds.mp hxU)

/-- Product cutoffs pulled back by the second projection. No measure
assumption on the deleted set is needed. -/
theorem box_cutoffs {Ω : Set ℂ} {ρ : ℂ → ℝ} {η : ℕ → ℂ → ℝ} {ε : ℕ → ℝ}
    {S : Set (ℂ × ℂ)} {χ : ℂ × ℂ → ℝ}
    (hη : ∀ n, LocallyLipschitz (η n)) (hsη : ∀ n, tsupport (η n) ⊆ Ω)
    (hr : ∀ n z, η n z ∈ Icc (0:ℝ) 1)
    (ht : ∀ z ∈ Ω, Tendsto (fun n => η n z) atTop (𝓝 1))
    (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (hl : ∀ n, ∀ z ∈ Ω, ∃ K : ℝ≥0, (K:ℝ) ≤ ε n * |ρ z| ∧
      ∃ U ∈ 𝓝 z, LipschitzOnWith K (η n) U)
    (hc : HasCompactSupport χ) (hs : MeasurableSet S) (hsub : S ⊆ Prod.snd ⁻¹' Ω)
    (hχ : tsupport χ ∩ (Prod.snd ⁻¹' Ω) ⊆ S) :
    Nonempty (Cutoffs volume S χ (fun z => ρ z.2)) := by
  let θ := fun n => η n ∘ (Prod.snd : ℂ × ℂ → ℂ)
  have hp : LipschitzWith 1 (Prod.snd : ℂ × ℂ → ℂ) := LipschitzWith.prod_snd
  have hθ : ∀ n, LocallyLipschitz (θ n) := fun n => (hη n).comp hp.locallyLipschitz
  refine ⟨⟨θ,ε,hθ,fun _ => hc.mul_right,?_,fun n x _ => hr n x.2,
    fun x hx => ht _ (hsub hx),he,he0,?_⟩⟩
  · intro n
    have hts : tsupport (θ n) ⊆ Prod.snd ⁻¹' tsupport (η n) := by
      refine closure_minimal ?_ (isClosed_tsupport _ |>.preimage continuous_snd)
      rw [show θ n = η n ∘ Prod.snd from rfl,support_comp_eq_preimage]
      exact preimage_mono (subset_tsupport _)
    intro x hx
    have hx' : x ∈ tsupport (θ n) := tsupport_mul_subset_right (f := χ) (g := θ n) hx
    exact hχ ⟨tsupport_mul_subset_left (f := χ) (g := θ n) hx,hsη n (hts hx')⟩
  · intro n
    letI : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    filter_upwards [ae_restrict_mem hs,
      ae_restrict_of_ae (locallyLipschitz_ae_diff (μ := volume) (hθ n))] with x hx hd
    obtain ⟨K,hK,U,hU,hL⟩ := hl n _ (hsub hx)
    have hp' : LipschitzOnWith K (θ n) (Prod.snd ⁻¹' U) := by
      simpa only [mul_one] using hL.comp hp.lipschitzOnWith (mapsTo_preimage _ _)
    exact ⟨hd,(norm_fderiv_le_of_lipschitzOn ℝ
      (continuous_snd.continuousAt.preimage_mem_nhds hU) hp').trans hK⟩

end Levi.Transverse.Plaque
