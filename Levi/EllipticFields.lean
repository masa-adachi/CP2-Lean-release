import Levi.PlaqueInterior

/-!
# Uniform local ellipticity from pointwise positivity

The coefficients extend across the deleted set. We therefore obtain the
constants in the plaque estimate on a compact set containing the closure
of the punctured box, then restrict to the open part of the box.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Fields.mono {U T : Set X} {A : X → Bilinear (Cot X)}
    {b : X → ℝ} {k C : ℝ} {v : X} (h : Fields U A b v k C) (hs : T ⊆ U) :
    Fields T A b v k C :=
  ⟨h.pos,h.nonneg,fun x hx => h.elliptic x (hs hx),fun x hx => h.lower x (hs hx),
    fun x hx => h.bound x (hs hx),h.smoothA.mono hs,h.smoothb.mono hs,
    fun x hx => h.dA x (hs hx),fun x hx => h.db x (hs hx)⟩

private theorem positive_minimum {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} (hs : IsCompact s) {f : Y → ℝ} (hc : ContinuousOn f s)
    (hp : ∀ x ∈ s, 0 < f x) : ∃ k > 0, ∀ x ∈ s, k ≤ f x := by
  by_cases he : s.Nonempty
  · obtain ⟨y,hy,h⟩ := hs.exists_isMinOn he hc
    exact ⟨f y,hp y hy,fun _ hx => h hx⟩
  · exact ⟨1,one_pos,fun x hx => (he ⟨x,hx⟩).elim⟩

variable [FiniteDimensional ℝ X]

/-- The lower bound is uniform in every cotangent direction, including
the zero covector. No symmetry hypothesis is needed. -/
theorem elliptic_of_compact {U : Set X} (hu : IsCompact U)
    {A : X → Bilinear (Cot X)} (ha : ContinuousOn A U)
    (hp : ∀ x ∈ U, ∀ u ≠ 0, 0 < A x u u) :
    ∃ k > 0, ∀ x ∈ U, ∀ u, k * ‖u‖^2 ≤ A x u u := by
  letI := FiniteDimensional.proper_real (Cot X)
  let S := sphere (0 : Cot X) 1
  have hc : ContinuousOn (fun z : X × Cot X => A z.1 z.2 z.2) (U ×ˢ S) :=
    ((ha.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hpos (z : X × Cot X) (hz : z ∈ U ×ˢ S) : 0 < A z.1 z.2 z.2 := by
    apply hp z.1 hz.1 z.2
    have hn : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨k,hk,h⟩ := positive_minimum (hu.prod (isCompact_sphere _ _)) hc hpos
  refine ⟨k,hk,?_⟩
  intro x hx u
  by_cases hz : u = 0
  · simp [hz]
  let w := ‖u‖⁻¹ • u
  have hw : w ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have he : ‖u‖ • w = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  calc
    _ ≤ A x w w * ‖u‖^2 :=
      mul_le_mul_of_nonneg_right (h (x,w) ⟨hx,hw⟩) (sq_nonneg _)
    _ = A x (‖u‖ • w) (‖u‖ • w) := by
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [he]

theorem fields_of_compact {V U : Set X} (hv : IsOpen V) (hu : IsCompact U) (hs : U ⊆ V)
    {A : X → Bilinear (Cot X)} {b : X → ℝ} (ha : ContDiffOn ℝ 1 A V)
    (hb : ContDiffOn ℝ 1 b V) (hp : ∀ x ∈ V, ∀ u ≠ 0, 0 < A x u u)
    (hq : ∀ x ∈ V, 0 < b x) (v : X) : ∃ k C, Fields U A b v k C := by
  obtain ⟨k₁,hk₁,he⟩ := elliptic_of_compact hu (ha.continuousOn.mono hs)
    (fun x hx => hp x (hs hx))
  obtain ⟨k₂,hk₂,hl⟩ := positive_minimum hu (hb.continuousOn.mono hs)
    (fun x hx => hq x (hs hx))
  obtain ⟨C₁,h₁⟩ := hu.exists_bound_of_continuousOn (f := A) (ha.continuousOn.mono hs)
  obtain ⟨C₂,h₂⟩ := hu.exists_bound_of_continuousOn (f := fun x => fderiv ℝ A x v)
    (((ha.continuousOn_fderiv_of_isOpen hv le_rfl).mono hs).clm_apply (continuousOn_const (c := v)))
  obtain ⟨C₃,h₃⟩ := hu.exists_bound_of_continuousOn (f := fun x => fderiv ℝ b x v)
    (((hb.continuousOn_fderiv_of_isOpen hv le_rfl).mono hs).clm_apply (continuousOn_const (c := v)))
  refine ⟨min k₁ k₂,max (max 0 C₁) (max C₂ C₃),lt_min hk₁ hk₂,
    (le_max_left _ _).trans (le_max_left _ _),?_,?_,?_,ha.mono hs,hb.mono hs,?_,?_⟩
  · exact fun x hx u => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (he x hx u)
  · exact fun x hx => (min_le_right _ _).trans (hl x hx)
  · exact fun x hx => (h₁ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact fun x hx => (h₂ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x hx => (h₃ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

end Levi.Transverse.Plaque
