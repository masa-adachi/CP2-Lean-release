import Levi.PlaqueWeak
import Levi.LipschitzIntegral

/-!
# Equation (5.2) in classical and weak form

A locally Lipschitz scalar test with compact support inside the open
domain yields a compactly supported locally Lipschitz product with each
component of the flux. The directional divergence of this product
integrates to zero. Outside the domain it vanishes on a neighborhood,
so no choices of boundary values of the flux enter this computation.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Filter Function MeasureTheory Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι]
variable {T : Set X} {A : X → Bilinear (Cot X)} {b ρ q : X → ℝ}
variable {a : ι → X → ℝ} {v : ι → X} {φ : X → ℝ}

/-- The zero extension of a localized component of the classical flux
is automatically locally Lipschitz, even near the deleted set. -/
theorem lip_component {g : X → ℝ} (ho : IsOpen T) (hg : ContDiffOn ℝ 1 g T)
    (hl : LocallyLipschitz φ) (hs : tsupport φ ⊆ T) :
    LocallyLipschitz (fun x => g x * φ x) := by
  intro x
  by_cases hx : x ∈ T
  · obtain ⟨k,U,hU,hu⟩ := (hg.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
    obtain ⟨l,V,hV,hv⟩ := hl x
    let p := fun y => (g y,φ y)
    have hp : LipschitzOnWith (max k l) p (U ∩ V) :=
      (hu.mono inter_subset_left).prodMk (hv.mono inter_subset_right)
    have hm : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) :=
      contDiff_fst.mul contDiff_snd
    obtain ⟨m,W,hW,hw⟩ := hm.locallyLipschitz (p x)
    have hc := hp.continuousOn.continuousAt (inter_mem hU hV)
    refine ⟨m * max k l,(U ∩ V) ∩ p ⁻¹' W,inter_mem (inter_mem hU hV)
      (hc.preimage_mem_nhds hW),?_⟩
    exact hw.comp (hp.mono inter_subset_left) ((mapsTo_preimage p W).mono_left inter_subset_right)
  · have he : (fun y => g y * φ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
      simp [hy]
    exact ((contDiffAt_const (c := (0:ℝ)) (𝕜 := ℝ) (n := 1)).congr_of_eventuallyEq
      he).exists_lipschitzOnWith

theorem pairing_eq_divergence (ho : IsOpen T) (ha : ∀ i, ContDiffOn ℝ 1 (a i) T)
    (hp : ∀ x ∈ T, ∀ L : Cot X, A x (fderiv ℝ q x) L = ∑ i, a i x * L (v i))
    (hd : ∀ x ∈ T, (∑ i, fderiv ℝ (a i) x (v i)) = b x * ρ x ^ 2 * reaction (q x))
    (hs : tsupport φ ⊆ T) {x : X} (hdφ : DifferentiableAt ℝ φ x) :
    pairing A b ρ q φ x = ∑ i, fderiv ℝ (fun y => a i y * φ y) x (v i) := by
  by_cases hx : x ∈ T
  · rw [pairing,hp x hx,← hd x hx,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := ((ha i).contDiffAt (ho.mem_nhds hx)).differentiableAt le_rfl
    rw [fderiv_mul hi hdφ]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [mul_comm (φ x)]
  · have he := not_mem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
    have h₀ : fderiv ℝ φ x = 0 := by rw [he.fderiv_eq,fderiv_zero]; rfl
    have hi (i : ι) : fderiv ℝ (fun y => a i y * φ y) x = 0 := by
      have hz : (fun y => a i y * φ y) =ᶠ[𝓝 x] (0 : X → ℝ) := by
        filter_upwards [he] with y hy
        simp [hy]
      rw [hz.fderiv_eq,fderiv_zero]
      rfl
    simp only [pairing,h₀,map_zero,he.eq_of_nhds,Pi.zero_apply,mul_zero,add_zero,
      hi,ContinuousLinearMap.zero_apply,Finset.sum_const_zero]

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Classical divergence in components implies (5.2) for every
compactly supported locally Lipschitz test. -/
theorem weak_of_divergence (μ : Measure X) [μ.IsAddHaarMeasure]
    (ho : IsOpen T) (ha : ∀ i, ContDiffOn ℝ 1 (a i) T)
    (hp : ∀ x ∈ T, ∀ L : Cot X, A x (fderiv ℝ q x) L = ∑ i, a i x * L (v i))
    (hd : ∀ x ∈ T, (∑ i, fderiv ℝ (a i) x (v i)) = b x * ρ x ^ 2 * reaction (q x)) :
    Weak μ T A b ρ q := by
  intro ψ hl hc hs
  let f := fun (i : ι) (x : X) => fderiv ℝ (fun y => a i y * ψ y) x (v i)
  have hi (i : ι) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = 0 :=
    integral_lip_direction μ (lip_component ho (ha i) hl hs) hc.mul_left (v i)
  obtain ⟨_,hψ⟩ := lipschitz_of_compact hl hc
  have he : pairing A b ρ q ψ =ᵐ[μ] (fun x => ∑ i, f i x) := by
    filter_upwards [hψ.ae_differentiableAt (μ := μ)] with x hx
    exact pairing_eq_divergence ho ha hp hd hs hx
  refine ⟨(integrable_finset_sum Finset.univ (fun i _ => (hi i).1)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finset_sum Finset.univ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hi i).2)

/-- Evaluate the divergence of the flux A applied to the differential
of q, in constant coordinates on the real vector space. -/
def divFlux (B : Basis ι ℝ X) (A : X → Bilinear (Cot X))
    (q : X → ℝ) (x : X) :=
  ∑ i, fderiv ℝ (fun y => A y (fderiv ℝ q y) (B.coord i).toContinuousLinearMap) x (B i)

omit [MeasurableSpace X] [BorelSpace X] in
theorem flux_components (B : Basis ι ℝ X) (D : Cot X →L[ℝ] ℝ) (L : Cot X) :
    D L = ∑ i, D (B.coord i).toContinuousLinearMap * L (B i) := by
  have h : L = ∑ i, L (B i) • (B.coord i).toContinuousLinearMap := by
    ext x
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hx := congrArg L (B.sum_repr x)
    rw [map_sum] at hx
    exact hx.symm.trans (Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl))
  have he := congrArg D h
  rw [map_sum] at he
  exact he.trans (Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]))

/-- The classical scalar equation on T suffices to test all the
compactly supported Lipschitz functions of the difference-quotient argument. -/
theorem weak_of_equation (μ : Measure X) [μ.IsAddHaarMeasure] (B : Basis ι ℝ X)
    (ho : IsOpen T) (ha : ContDiffOn ℝ 1 A T) (hq : ContDiffOn ℝ 2 q T)
    (hd : ∀ x ∈ T, divFlux B A q x = b x * ρ x ^ 2 * reaction (q x)) :
    Weak μ T A b ρ q := by
  apply weak_of_divergence μ (v := fun i => B i)
    (a := fun i y => A y (fderiv ℝ q y) (B.coord i).toContinuousLinearMap) ho
  · exact fun _ => (ha.clm_apply (hq.fderiv_of_isOpen ho (by norm_num))).clm_apply contDiffOn_const
  · exact fun _ _ L => flux_components B _ L
  · exact hd

end Levi.Transverse.Plaque
