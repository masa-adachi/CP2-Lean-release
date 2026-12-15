import Levi.PlaneEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local estimates for the averaged logarithmic correction in Lemma 3.3

The finite sum uses the weights of the partition on the full product.
Its differential includes both transverse derivatives and derivatives
of the weights. Pulling back a transverse integrable bound through the
second projection costs the area of the plaque disk.
-/
noncomputable section
namespace Levi.Transverse

open Set Filter Topology MeasureTheory

variable {ι : Type*} {A V Ω : Set ℂ} {ρ : ℂ → ℝ}
  {w : ι → ℂ × ℂ → ℝ} {h : ι → ℂ → ℝ}

def overlapSum [Fintype ι] (w : ι → ℂ × ℂ → ℝ) (h : ι → ℂ → ℝ) (p : ℂ × ℂ) :=
  ∑ j, w j p * h j p.2

theorem overlapSum_zero [Fintype ι] {z t : ℂ}
    (hw : ∀ j, ContinuousAt (w j) (z,t))
    (ht : ∀ j, Tendsto (h j) (𝓝[Ω] t) (𝓝 0)) :
    Tendsto (overlapSum w h) (𝓝[Prod.snd ⁻¹' Ω] (z,t)) (𝓝 0) := by
  have hp : Tendsto Prod.snd (𝓝[Prod.snd ⁻¹' Ω] (z,t)) (𝓝[Ω] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.continuousWithinAt,eventually_mem_nhdsWithin⟩
  have hl (j : ι) : Tendsto (fun p : ℂ × ℂ => w j p * h j p.2)
      (𝓝[Prod.snd ⁻¹' Ω] (z,t)) (𝓝 (w j (z,t) * 0)) :=
    Tendsto.mul (hw j).continuousWithinAt ((ht j).comp hp)
  simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
    (fun j _ => hl j)

/-- Uniform boundedness on a relatively compact transverse section. -/
theorem overlap_bound {g : ℂ → ℝ} (hV : IsCompact V) (ho : IsOpen Ω)
    (hh : ∀ t ∈ V ∩ Ω, ContinuousAt g t)
    (ht : ∀ t ∈ V \ Ω, Tendsto g (𝓝[Ω] t) (𝓝 0)) :
    ∃ M : ℝ, ∀ t ∈ V ∩ Ω, ‖g t‖ ≤ M := by
  have hc : ContinuousOn (Ω.indicator g) V := by
    intro t hv
    apply ContinuousAt.continuousWithinAt
    by_cases hy : t ∈ Ω
    · apply (hh t ⟨hv,hy⟩).congr
      filter_upwards [ho.mem_nhds hy] with y h
      exact (indicator_of_mem h _).symm
    · change Tendsto _ _ _
      rw [indicator_of_not_mem hy]
      have hf : Tendsto (Ω.indicator g) (𝓝[Ω] t) (𝓝 0) :=
        (ht t ⟨hv,hy⟩).congr' (eventually_mem_nhdsWithin.mono fun _ h => (indicator_of_mem h g).symm)
      have hg : Tendsto (Ω.indicator g) (𝓝[Ωᶜ] t) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ h =>
          (indicator_of_not_mem h g).symm)
      simpa only [← nhdsWithin_union,union_compl_self,nhdsWithin_univ] using
        (tendsto_sup.mpr ⟨hf,hg⟩)
  obtain ⟨M,hM⟩ := hV.exists_bound_of_continuousOn hc
  exact ⟨M,fun t hv => by simpa [hv.2] using hM t hv.1⟩

/-- Transverse energy estimates can be used on the ambient product. -/
theorem transverse_integrable {D : Set ℂ} {g : ℂ → ℝ} (hA : IsCompact A)
    (hi : IntegrableOn g D volume) :
    IntegrableOn (fun z : ℂ × ℂ => g z.2) (A ×ˢ D) volume := by
  have h1 : IntegrableOn (fun _ => (1:ℝ)) A volume :=
    integrableOn_const.mpr (Or.inr hA.measure_lt_top)
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  simpa only [one_mul] using h1.integrable.mul_prod hi.integrable

namespace ProductEnergy

private def density (ρ : ℂ → ℝ) (f : ℂ × ℂ → ℝ) (x : ℂ × ℂ) :=
  ‖fderiv ℝ f x‖^2 + (ρ x.2 * f x)^2

private theorem cont {f : ℂ × ℂ → ℝ} {D : Set ℂ}
    (hf : ∀ p ∈ A ×ˢ D, ContDiffAt ℝ 1 f p) (hr : ContinuousOn ρ D) :
    ContinuousOn (density ρ f) (A ×ˢ D) := by
  have hd : ContinuousOn (fderiv ℝ f) (A ×ˢ D) := fun p hp =>
    ((hf p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hg : ContinuousOn f (A ×ˢ D) := fun p hp => (hf p hp).continuousAt.continuousWithinAt
  exact (hd.norm.pow 2).add (((hr.comp continuous_snd.continuousOn fun _ hx => hx.2).mul hg).pow 2)

private theorem add {a b : ℂ × ℂ → ℝ} {D : Set ℂ}
    (hm : MeasurableSet (A ×ˢ D)) (hr : ContinuousOn ρ D)
    (ha : ∀ p ∈ A ×ˢ D, ContDiffAt ℝ 1 a p) (hb : ∀ p ∈ A ×ˢ D, ContDiffAt ℝ 1 b p)
    (hia : IntegrableOn (density ρ a) (A ×ˢ D) volume)
    (hib : IntegrableOn (density ρ b) (A ×ˢ D) volume) :
    IntegrableOn (density ρ (fun p => a p + b p)) (A ×ˢ D) volume := by
  have hc := cont (f := fun p => a p + b p) (A := A) (fun p hp => (ha p hp).add (hb p hp)) hr
  apply ((hia.integrable.add hib).const_mul 2).mono' (hc.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with p hp
  simp only [density,Pi.add_apply,Real.norm_eq_abs,
    fderiv_add ((ha p hp).differentiableAt le_rfl) ((hb p hp).differentiableAt le_rfl)]
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (fderiv ℝ a p) (fderiv ℝ b p)) 2
  linarith only [h,sq_nonneg (‖fderiv ℝ a p‖-‖fderiv ℝ b p‖),
    sq_nonneg (ρ p.2 * a p - ρ p.2 * b p)]

private theorem single_bound {g : ℂ → ℝ} {a : ℂ × ℂ → ℝ} {p : ℂ × ℂ} {B M R : ℝ}
    (ha : DifferentiableAt ℝ a p) (hg : DifferentiableAt ℝ g p.2)
    (hb : ‖a p‖ ≤ B) (hm : ‖fderiv ℝ a p‖ ≤ M) (hr : ‖g p.2‖ ≤ R) :
    density ρ (fun y => a y * g y.2) p ≤
      2 * B^2 * (‖fderiv ℝ g p.2‖^2 + (ρ p.2 * g p.2)^2) + 2 * (R * M)^2 := by
  have hd : HasFDerivAt (fun p : ℂ × ℂ => g p.2)
      ((fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    hg.hasFDerivAt.comp p hasFDerivAt_snd
  have hs := ((fderiv ℝ g p.2).opNorm_comp_le (ContinuousLinearMap.snd ℝ ℂ ℂ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
  have h1 : ‖fderiv ℝ (fun y => a y * g y.2) p‖ ≤ B * ‖fderiv ℝ g p.2‖ + R * M := by
    rw [fderiv_mul ha hd.differentiableAt, hd.fderiv]
    apply (norm_add_le _ _).trans
    refine le_trans (add_le_add
      (norm_smul_le (a p) ((fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
      (norm_smul_le (g p.2) (fderiv ℝ a p))) ?_
    exact add_le_add (mul_le_mul hb hs (norm_nonneg _) ((norm_nonneg _).trans hb))
      (mul_le_mul hr hm (norm_nonneg _) ((norm_nonneg _).trans hr))
  have h2 : a p ^ 2 ≤ B ^ 2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  simp only [density]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sq_nonneg (B * ‖fderiv ℝ g p.2‖ - R * M),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (ρ p.2 * g p.2)),
    sq_nonneg (B * (ρ p.2 * g p.2))]

end ProductEnergy

open ProductEnergy

/-- The local averaged correction has finite energy for the full differential
in the product chart. No partition-of-unity identity is needed in this estimate. -/
theorem glued_energy [Fintype ι] (hA : IsCompact A) (hV : IsCompact V) (ho : IsOpen Ω)
    (hw : ∀ j, ∀ p ∈ A ×ˢ V, ContDiffAt ℝ 1 (w j) p)
    (hh : ∀ j, ∀ t ∈ V ∩ Ω, ContDiffAt ℝ 1 (h j) t)
    (hr : ContinuousOn ρ (V ∩ Ω))
    (ht : ∀ j, ∀ t ∈ V \ Ω, Tendsto (h j) (𝓝[Ω] t) (𝓝 0))
    (hi : ∀ j, IntegrableOn (fun x => ‖fderiv ℝ (h j) x‖^2 + (ρ x * h j x)^2) (V ∩ Ω) volume) :
    IntegrableOn (fun p => ‖fderiv ℝ (overlapSum w h) p‖^2 + (ρ p.2 * overlapSum w h p)^2)
      (A ×ˢ (V ∩ Ω)) volume := by
  classical
  let D := A ×ˢ (V ∩ Ω)
  have hm : MeasurableSet D := hA.measurableSet.prod (hV.measurableSet.inter ho.measurableSet)
  have hs : D ⊆ A ×ˢ V := fun _ hx => ⟨hx.1,hx.2.1⟩
  have reg (i : ι) (p : ℂ × ℂ) (hp : p ∈ D) : ContDiffAt ℝ 1 (fun y : ℂ × ℂ => w i y * h i y.2) p :=
    (hw i p (hs hp)).mul ((hh i p.2 hp.2).comp p contDiffAt_snd)
  have single (i : ι) : IntegrableOn (density ρ (fun y => w i y * h i y.2)) D volume := by
    obtain ⟨B,hB⟩ := (hA.prod hV).exists_bound_of_continuousOn
      (show ContinuousOn (w i) (A ×ˢ V) from fun x hx => (hw i x hx).continuousAt.continuousWithinAt)
    obtain ⟨M,hM⟩ := (hA.prod hV).exists_bound_of_continuousOn
      (show ContinuousOn (fderiv ℝ (w i)) (A ×ˢ V) from fun x hx =>
        ((hw i x hx).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt)
    obtain ⟨R,hR⟩ := overlap_bound (g:=h i) hV ho (fun x hx => (hh i x hx).continuousAt) (ht i)
    have he : IntegrableOn (fun _ => 2 * (R * M)^2) D volume :=
      integrableOn_const.mpr (Or.inr (lt_of_le_of_lt (measure_mono hs) (hA.prod hV).measure_lt_top))
    have htp := transverse_integrable hA (hi i)
    have hc := ProductEnergy.cont (f:=fun p => w i p * h i p.2) (A:=A) (reg i) hr
    apply ((htp.integrable.const_mul (2 * B^2)).add he).mono' (hc.aestronglyMeasurable hm)
    filter_upwards [ae_restrict_mem hm] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ density ρ (fun p => w i p * h i p.2) p from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact single_bound (ρ:=ρ) ((hw i p (hs hp)).differentiableAt le_rfl)
      ((hh i _ hp.2).differentiableAt le_rfl) (hB p (hs hp)) (hM p (hs hp)) (hR _ hp.2)
  have aux (s : Finset ι) :
      IntegrableOn (density ρ (fun p => ∑ j ∈ s, w j p * h j p.2)) D volume := by
    induction s using Finset.induction_on with
    | empty =>
      unfold density
      simp [IntegrableOn]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ProductEnergy.add hm hr (reg i)
        (fun p hp => ContDiffAt.sum fun j _ => reg j p hp) (single i) ih
  exact aux Finset.univ

end Levi.Transverse
