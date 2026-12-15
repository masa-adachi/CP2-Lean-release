import Levi.BundleXi
import Levi.BundleLimit
import Levi.BundleSlope
import Levi.BundleAffineIBP

/-!
# Vanishing of the cutoff integral on a single affine patch

The product with the cutoff extends continuously across the deleted set.
After affine change of variables, the derivative of the cutoff is bounded
by its local Lipschitz constant times a fixed chart constant. The resulting
error is a vanishing scalar multiple of the integrable projective cost.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology MeasureTheory Levi.Reference ConeMetric
open scoped ContDiff

variable {K : Set P} {M : P → ℝ}

theorem cut_product_continuous (hc : IsClosed K) (c : MetricCutoffs K M)
    {f : P → ℝ} (hf : ContinuousOn f Kᶜ) (n : ℕ) :
    Continuous (fun x => c.cut n x * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ Kᶜ
  · exact (c.lip n).continuous.continuousAt.mul (hf.continuousAt (hc.isOpen_compl.mem_nhds hx))
  have hs : x ∉ tsupport (c.cut n) := fun h => hx (c.support n h)
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hs] with y hy
  simp [hy]

private theorem cut_affine_integral (m : Fin 3) (hc : IsClosed K) (c : MetricCutoffs K M)
    {X : Vec → Vec → Vec → Vec → ℂ} {f : P → ℝ} (hf : ContinuousOn f Kᶜ)
    (hd : ∀ z, (chart m).symm z ∈ Kᶜ →
      coordDiv m X z = chartDensity z * f ((chart m).symm z)) (n : ℕ) :
    Integrable (fun z => (c.cut n ∘ (chart m).symm) z * coordDiv m X z) volume ∧
    (∫ x, c.cut n x * f x ∂fs) =
      ∫ z, (c.cut n ∘ (chart m).symm) z * coordDiv m X z ∂volume := by
  let g := fun x => c.cut n x * f x
  have hg : Continuous g := cut_product_continuous hc c hf n
  have h0 (x : P) (hx : x ∉ Kᶜ) : c.cut n x = 0 := by
    by_contra h
    exact hx (c.support n (subset_tsupport (c.cut n) h))
  have he : (fun z => (c.cut n ∘ (chart m).symm) z * coordDiv m X z) =
      fun z => chartDensity z * g ((chart m).symm z) := by
    funext z
    simp only [Function.comp_apply,g]
    by_cases hx : (chart m).symm z ∈ Kᶜ
    · rw [hd z hx,mul_left_comm]
    simp [h0 _ hx]
  have hi : Integrable g fs := hg.integrable_of_hasCompactSupport (isClosed_tsupport g).isCompact
  have he' : Kᶜ.indicator g = g := by
    funext x
    by_cases hx : x ∈ Kᶜ
    · exact indicator_of_mem hx g
    simp only [indicator_of_not_mem hx,g,h0 x hx,zero_mul]
  rw [he]
  refine ⟨?_,affine_integral m hg⟩
  simpa only [he'] using affine_cost m hc hi.integrableOn

theorem patch_limit (m : Fin 3) {K : Set P} (hc : IsClosed K) {M : P → ℝ}
    (c : MetricCutoffs K M) {X : Vec → Vec → Vec → Vec → ℂ} {b f : P → ℝ}
    (hi : IntegrableOn b Kᶜ fs) (hn : ∀ x ∈ Kᶜ, 0 ≤ b x) (hf : ContinuousOn f Kᶜ)
    (hs : ∀ z, (chart m).symm z ∈ Kᶜ → ∀ p q r,
      ContDiffAt ℝ ∞ (fun v => X v p q r) (rep m z))
    (hd : ∀ z, (chart m).symm z ∈ Kᶜ →
      coordDiv m X z = chartDensity z * f ((chart m).symm z))
    (s : Set PlanePair) (hk : IsCompact s)
    (hv : ∀ z ∉ s, ∀ p q r, X (rep m z) p q r = 0)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, (chart m).symm z ∈ Kᶜ → ∀ p q r : Vec,
      p ∈ directions m → q ∈ directions m → r ∈ directions m →
      M ((chart m).symm z) * ‖X (rep m z) p q r‖ ≤
        C * (chartDensity z * b ((chart m).symm z))) :
    Tendsto (fun n => ∫ x, c.cut n x * f x ∂fs) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb'⟩ := hb
  obtain ⟨L,hL,hsl⟩ := chart_slope m s hk
  let B := fun z => chartDensity z * Kᶜ.indicator b ((chart m).symm z)
  have hB : Integrable B volume := affine_cost m hc hi
  have hp (z) : 0 ≤ B z := by
    apply mul_nonneg (chartDensity_pos z).le
    by_cases hz : (chart m).symm z ∈ Kᶜ
    · rw [indicator_of_mem hz]
      exact hn _ hz
    rw [indicator_of_not_mem hz]
  have ht : Tendsto (fun n => 4 * ((c.t n * L * C) * ∫ z, B z ∂volume)) atTop (𝓝 0) := by
    simpa using (((c.small.mul_const L).mul_const C).mul_const (∫ z, B z ∂volume)).const_mul 4
  apply squeeze_zero_norm (fun n => ?_) ht
  obtain ⟨hi',he⟩ := cut_affine_integral m hc c hf hd n
  rw [Real.norm_eq_abs,he,← integral_const_mul]
  let φ := c.cut n ∘ (chart m).symm
  have hl : LocallyLipschitz φ := (c.lip n).comp (chart_lipschitz m)
  have hφ (z) (hz : z ∈ tsupport φ) : (chart m).symm z ∈ Kᶜ := by
    apply c.support n
    have ht' : tsupport φ ⊆ (chart m).symm ⁻¹' tsupport (c.cut n) :=
      closure_minimal (fun _ hy => subset_tsupport (c.cut n) hy)
        ((isClosed_tsupport _).preimage (chart_symm_cont m))
    exact ht' hz
  have hn' (z) : 0 ≤ c.t n * L * C * B z :=
    mul_nonneg (mul_nonneg (mul_nonneg (c.nonneg n) hL) hC) (hp z)
  refine affine_ibp m hl (fun z hz => hs z (hφ z hz)) ?_
    (hB.const_mul (c.t n * L * C)) ?_ hn' hi'
  · intro p q r
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro z hz
    by_contra h
    exact hz (by simp [hv z h p q r])
  intro z hz p q r h₁ h₂ h₃
  by_cases hy : z ∈ s
  · have hx := hφ z hz
    obtain ⟨A,hA,U,hU,hcut⟩ := c.control n _ hx
    have hd' := (hsl z hy (c.cut n) A U hU hcut).trans (mul_le_mul_of_nonneg_left hA hL)
    calc
      _ ≤ L * (c.t n * M ((chart m).symm z)) * ‖X (rep m z) p q r‖ :=
        mul_le_mul_of_nonneg_right hd' (norm_nonneg _)
      _ = (c.t n * L) * (M ((chart m).symm z) * ‖X (rep m z) p q r‖) := by ring
      _ ≤ (c.t n * L) * (C * (chartDensity z * b ((chart m).symm z))) :=
        mul_le_mul_of_nonneg_left (hb' z hy hx p q r h₁ h₂ h₃) (mul_nonneg (c.nonneg n) hL)
      _ = _ := by simp only [B,indicator_of_mem hx,mul_assoc]
  · rw [hv z hy,norm_zero,mul_zero]
    exact hn' z

end Levi.CP2.Bundle
