import Levi.BundleNear
import Levi.BundleXiCost
import Levi.BundleContinuity
import Levi.BundleCancel
import Levi.BundlePsi
import Levi.BundleTransgression

/-! # Control of the combined density and primitive in Lemma 6.1 -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

theorem totalXi_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) (hv : v ≠ 0) (hx : point v ∈ Kᶜ)
    (p q r : Vec) : ContDiffAt ℝ ∞ (fun w => totalXi h K j χ u w p q r) v :=
  xi_smooth F (pot_smooth h hk A hu hv hx) (lifted_smooth h hk A hu v hv hx)
    (reference_smooth h A v hv (by simp)) (psi_smooth F (pot_smooth h hk A hu hv hx)) p q r

theorem liftCost_integrable (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    IntegrableOn (liftCost h hk A u) Kᶜ fs :=
  (integrableOn_iff_comap_subtypeVal hk.compact.isClosed.measurableSet.compl).mpr
    (global_6_6 h hk A hu)

theorem integrable_majorant (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    IntegrableOn (fun x => 1 + liftCost h hk A u x) Kᶜ fs :=
  (integrable_const (1:ℝ)).add (liftCost_integrable h hk A hu)

theorem density_integrable (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    IntegrableOn (density F (correctedLog h K j χ u)) Kᶜ fs := by
  have hc := hk.compact.isClosed
  have hD := density_continuousOn F hc (fun _ hx => correctedLog_smooth h hk A hu hx)
  obtain ⟨C,he⟩ := density_near h hk A hu
  obtain ⟨U,ho,hku,hU⟩ := eventually_nhdsSet_iff_exists.mp (eventually_inf_principal.mp he)
  have hk' : Uᶜ ⊆ Kᶜ := compl_subset_compl.mpr hku
  obtain ⟨M,hM⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn (hD.mono hk')
  have hi := (integrable_const (|M|)).add ((liftCost_integrable h hk A hu).const_mul |C|)
  refine hi.mono' (hD.aestronglyMeasurable hc.measurableSet.compl) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet.compl] with y hy
  have hn := liftCost_nn h hk A u hy
  by_cases h : y ∈ U
  · rw [Real.norm_eq_abs]
    exact (hU y h hy).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hn).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  · exact (hM y h).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hn)))

theorem xi_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, ∀ v : Vec, v ≠ 0 → point v = y → 1 ≤ weight v →
      ∀ p q r : Vec, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖r‖ ≤ 1 →
        (initial h hk A).rootWeight y * ‖totalXi h K j χ u v p q r‖ ≤
          100000 * liftCost h hk A u y := by
  let a := liftedEta h K j χ u
  filter_upwards [defect_near h hk A hu,cancellation_near h hk A hu,
    show ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, y ∈ Kᶜ from
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hy => hy)] with y he hx hy v hv h0 hw
      p q r hp hq hr
  subst y
  have hb := xi_cost F (a := a) (X := totalXi h K j χ u) (pot_smooth h hk A hu hv hy)
    (he v hv rfl) (hx v hv rfl) p q r
  have heq : Equivariant K a := combine_equivariant h A _
  have hf : SmoothOff K a := lifted_smooth h hk A hu
  have ha : ‖a v‖ ≤ size a (point v) := by
    rw [size_eq heq hv hy]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr hw)
  have hd : ‖dOne a v‖ ≤ dSize a (point v) := by
    rw [dSize_eq hk.compact.isClosed heq hf hv hy]
    exact le_mul_of_one_le_left (norm_nonneg (dOne a v)) hw
  have hpa := (norm_nonneg (a v)).trans ha
  have hpd := (norm_nonneg (dOne a v)).trans hd
  let m := (initial h hk A).rootWeight (point v)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hsq : m ^ 2 = 1 + (initial h hk A).E (point v) := (initial h hk A).root_sq ⟨_,hy⟩
  have h₁ : 100000 * ‖a v‖ * ‖dOne a v‖ * ‖p‖ * ‖q‖ * ‖r‖ ≤
      100000 * size a (point v) * dSize a (point v) := by
    calc
      _ ≤ 100000 * size a (point v) * dSize a (point v) * 1 * 1 * 1 := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (hb.trans h₁) hm).trans ?_
  change m * _ ≤ 100000 * ((1 + (initial h hk A).E (point v)) * size a (point v)^2 +
    dSize a (point v)^2)
  rw [← hsq,← mul_pow]
  nlinarith [sq_nonneg (m * size a (point v) - dSize a (point v)),
    sq_nonneg (m * size a (point v)),sq_nonneg (dSize a (point v))]

end Levi.CP2.Bundle
