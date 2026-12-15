import Levi.BundleEstimate
import Levi.BundleAffineIBP

/-!
# A common majorant on compact parts of an affine chart

Near the deleted set we use the energy estimate for the combined primitive.
On the remaining compact set the finitely many coordinate coefficients are
continuous. Positivity of the chart density converts both estimates to a
single bound with respect to affine Lebesgue measure.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ}

theorem norm_direction {m : Fin 3} {p : Vec} (hp : p ∈ directions m) : ‖p‖ = 1 := by
  simp only [directions,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> simp [norm_eps,norm_smul]

private theorem core_bound (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (m : Fin 3) {t : Set PlanePair} (ht : IsCompact t)
    (htK : MapsTo (chart m).symm t Kᶜ) :
    ∃ M : ℝ, ∀ z ∈ t, ∀ p q r : Vec,
      p ∈ directions m → q ∈ directions m → r ∈ directions m →
      (initial h hk A).rootWeight ((chart m).symm z) *
        ‖totalXi h K j χ u (rep m z) p q r‖ ≤ M := by
  have hw : ContinuousOn (fun z => (initial h hk A).rootWeight ((chart m).symm z)) t :=
    ((continuousOn_const.add (initial h hk A).continuous).sqrt).comp
      (chart_symm_cont m).continuousOn htK
  have hX (p q r : Vec) :
      ContinuousOn (fun z => totalXi h K j χ u (rep m z) p q r) t := by
    intro z hz
    have hx : point (rep m z) ∈ Kᶜ := by rw [point_eq (rep_ne _ _)]; exact htK hz
    exact ((totalXi_smooth h hk A hu (rep_ne m z) hx p q r).continuousAt.comp
      (continuous_rep m).continuousAt).continuousWithinAt
  choose C hC using fun p q r => ht.exists_bound_of_continuousOn (hw.mul (hX p q r).norm)
  have hD : (directions m).Finite := by
    unfold directions
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  obtain ⟨M,hM⟩ := ((hD.prod (hD.prod hD)).image
    (fun s : Vec × Vec × Vec => C s.1 s.2.1 s.2.2)).bddAbove
  refine ⟨M,?_⟩
  intro z hz p q r hp hq hr
  have hb : C p q r ≤ M := hM ⟨(p,q,r),⟨hp,hq,hr⟩,rfl⟩
  exact (le_abs_self _).trans ((hC p q r z hz).trans hb)

private theorem chart_inverse_bound {s : Set PlanePair} (hs : IsCompact s) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z ∈ s, 1 ≤ N * chartDensity z := by
  have h : Continuous (fun z => (chartDensity z)⁻¹) :=
    chartDensity_continuous.inv₀ (fun z => (chartDensity_pos z).ne')
  obtain ⟨N,hN⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  refine ⟨|N|,abs_nonneg _,?_⟩
  intro z hz
  have hb : (chartDensity z)⁻¹ ≤ |N| :=
    (le_abs_self _).trans ((hN z hz).trans (le_abs_self _))
  exact (inv_mul_cancel₀ (chartDensity_pos z).ne').symm.le.trans
    (mul_le_mul_of_nonneg_right hb (chartDensity_pos z).le)

theorem patch_majorant (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (m : Fin 3) {w : P → ℝ} (hw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (s : Set PlanePair) (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, (chart m).symm z ∈ Kᶜ → ∀ p q r : Vec,
      p ∈ directions m → q ∈ directions m → r ∈ directions m →
      (initial h hk A).rootWeight ((chart m).symm z) *
        ‖(w (point (rep m z)) : ℂ) * totalXi h K j χ u (rep m z) p q r‖ ≤
        C * (chartDensity z * (1 + liftCost h hk A u ((chart m).symm z))) := by
  obtain ⟨U,ho,hku,hU⟩ := eventually_nhdsSet_iff_exists.mp
    (eventually_inf_principal.mp (xi_near h hk A hu))
  let t := s ∩ (chart m).symm ⁻¹' Uᶜ
  have ht : IsCompact t := hs.inter_right (ho.isClosed_compl.preimage (chart_symm_cont m))
  have hmap : MapsTo (chart m).symm t Kᶜ := fun _ hz => compl_subset_compl.mpr hku hz.2
  obtain ⟨M,hM⟩ := core_bound h hk A hu m ht hmap
  obtain ⟨N,hN,hN'⟩ := chart_inverse_bound hs
  let D := max 100000 M
  have hD : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 100000).trans (le_max_left _ _)
  refine ⟨D*N,mul_nonneg hD hN,?_⟩
  intro z hz hx p q r hp hq hr
  have hn := liftCost_nn h hk A u hx
  have hW : 0 ≤ (initial h hk A).rootWeight ((chart m).symm z) := Real.sqrt_nonneg _
  have hw' : ‖(w (point (rep m z)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hw _).1]
    exact (hw _).2
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hw') hW).trans
  have hD' : D ≤ D * N * chartDensity z := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hD (hN' z hz)
  rw [← mul_assoc (D*N)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hD' (by positivity))
  by_cases hnear : (chart m).symm z ∈ U
  · have hrep : 1 ≤ weight (rep m z) := by
      rw [weight_rep]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
    apply (hU _ hnear hx _ (rep_ne m z) (point_eq (rep_ne m z)) hrep p q r
      (norm_direction hp).le (norm_direction hq).le (norm_direction hr).le).trans
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) hn hD
  · apply (hM z ⟨hz,hnear⟩ p q r hp hq hr).trans
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hD (le_add_of_nonneg_right hn))

end Levi.CP2.Bundle
