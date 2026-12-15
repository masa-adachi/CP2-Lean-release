import Levi.PlaqueIntegrable

/-!
# The smooth splitting estimate in (6.6)

The coefficients of the lift and their first derivatives are bounded
on a whole neighborhood. On its deleted part, only derivatives with
one argument tangent to the plaque enter the estimate.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.Transverse.Plaque

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set ℂ} {q m : PlanePair → ℝ} {F H : PlanePair → W} {z₀ : PlanePair} {C : ℝ}

def plaqueLift (q : PlanePair → ℝ) (F H : PlanePair → W) (z : PlanePair) :=
  fderiv ℝ q z (1,0) • F z + fderiv ℝ q z (Complex.I,0) • H z

private theorem coefficient_bound (hF : ContDiffAt ℝ 1 F z₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 z₀,
      DifferentiableAt ℝ F z ∧ ‖F z‖ ≤ M ∧ ‖fderiv ℝ F z‖ ≤ M := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num)
  let M := ‖F z₀‖ + ‖fderiv ℝ F z₀‖ + 1
  have h₁ : ‖F z₀‖ < M := by unfold M; linarith [norm_nonneg (fderiv ℝ F z₀)]
  have h₂ : ‖fderiv ℝ F z₀‖ < M := by unfold M; linarith [norm_nonneg (F z₀)]
  refine ⟨M,(norm_nonneg _).trans h₁.le,?_⟩
  filter_upwards [hF.eventually (by simp),hF.continuousAt.norm.tendsto.eventually_lt_const h₁,
    hd.continuousAt.norm.tendsto.eventually_lt_const h₂] with z hz h₃ h₄
  exact ⟨hz.differentiableAt le_rfl,h₃.le,h₄.le⟩

private theorem lift_summand {a : PlanePair → ℝ} {z : PlanePair} {M R r t : ℝ}
    (ha : DifferentiableAt ℝ a z) (ha₀ : ‖a z‖ ≤ R) (ha₁ : ‖fderiv ℝ a z‖ ≤ R)
    (ha₂ : ‖r • a z‖ ≤ R)
    (hF : DifferentiableAt ℝ F z) (hF₀ : ‖F z‖ ≤ M) (hF₁ : ‖fderiv ℝ F z‖ ≤ M)
    (ht : t ≤ C * r) :
    t * ‖a z • F z‖ ≤ |C| * M * R ∧
      ‖fderiv ℝ (fun y => a y • F y) z‖ ≤ 2 * M * R := by
  have hr := (norm_nonneg _).trans ha₀
  constructor
  · have h₀ : t ≤ |C| * ‖r‖ := ht.trans (by
      rw [Real.norm_eq_abs,← abs_mul]; exact le_abs_self _)
    rw [norm_smul] at ha₂ ⊢
    calc
      _ ≤ |C| * ‖r‖ * (‖a z‖ * ‖F z‖) :=
        mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = |C| * ‖F z‖ * (‖r‖ * ‖a z‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hF₀ (abs_nonneg _)) ha₂
        (by positivity) (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hF₀))
  · rw [fderiv_smul ha hF]
    apply (norm_add_le _ _).trans
    have h₁ := norm_smul (a z) (fderiv ℝ F z)
    have h₂ := (fderiv ℝ a z).norm_smulRight_apply (F z)
    apply (add_le_add h₁.le h₂.le).trans
    exact (add_le_add (mul_le_mul ha₀ hF₁ (norm_nonneg _) hr)
      (mul_le_mul ha₁ hF₀ (norm_nonneg _) hr)).trans_eq (by ring)

private theorem bound_terms (a b c d e f : ℝ) :
    let R := Real.sqrt (1 + a^2 + b^2 + c^2 + d^2 + e^2 + f^2)
    a ≤ R ∧ c ≤ R ∧ d ≤ R ∧ e ≤ R ∧ f ≤ R := by
  dsimp only
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Real.le_sqrt_of_sq_le <;> linarith

/-- Pointwise bound for the weighted lift and its full derivative. Both
coefficients are defined on a neighborhood across the deleted set. -/
theorem plaqueLift_bound (hF : ContDiffAt ℝ 1 F z₀) (hH : ContDiffAt ℝ 1 H z₀)
    (hq : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' Ω] z₀, ContDiffAt ℝ 2 q z)
    (hm : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' Ω] z₀, 0 ≤ m z ∧ m z ≤ C * densityOn Ω z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in 𝓝[Prod.snd ⁻¹' Ω] z₀,
      (m z * ‖plaqueLift q F H z‖)^2 + ‖fderiv ℝ (plaqueLift q F H) z‖^2 ≤
        D * plaqueMajorant Ω q z := by
  obtain ⟨M,_,hM⟩ := coefficient_bound hF
  obtain ⟨N,_,hN⟩ := coefficient_bound hH
  refine ⟨(|C| * M + |C| * N)^2 + (2 * M + 2 * N)^2,by positivity,?_⟩
  filter_upwards [hq,hm,eventually_nhdsWithin_of_eventually_nhds hM,
    eventually_nhdsWithin_of_eventually_nhds hN] with z hz hm' hf hh
  let a (y : PlanePair) := fderiv ℝ q y (1,0)
  let b (y : PlanePair) := fderiv ℝ q y (Complex.I,0)
  let R := Real.sqrt (plaqueMajorant Ω q z)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ q) z := hz.fderiv_right (by norm_num)
  have ha : DifferentiableAt ℝ a z := (hd.clm_apply contDiffAt_const).differentiableAt le_rfl
  have hb : DifferentiableAt ℝ b z := (hd.clm_apply contDiffAt_const).differentiableAt le_rfl
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := bound_terms ‖fderiv ℝ q z‖ ‖densityOn Ω z • q z‖
    ‖fderiv ℝ a z‖ ‖densityOn Ω z • a z‖ ‖fderiv ℝ b z‖ ‖densityOn Ω z • b z‖
  have ha₀ : ‖a z‖ ≤ R := ((fderiv ℝ q z).le_opNorm (1,0)).trans (by
    rw [show ‖((1,0) : PlanePair)‖ = 1 by simp [Prod.norm_def],mul_one]; exact h₀)
  have hb₀ : ‖b z‖ ≤ R := ((fderiv ℝ q z).le_opNorm (Complex.I,0)).trans (by
    rw [show ‖((Complex.I,0) : PlanePair)‖ = 1 by simp [Prod.norm_def],mul_one]; exact h₀)
  obtain ⟨ha₁,ha₂⟩ := lift_summand ha ha₀ h₁ h₂ hf.1 hf.2.1 hf.2.2 hm'.2
  obtain ⟨hb₁,hb₂⟩ := lift_summand hb hb₀ h₃ h₄ hh.1 hh.2.1 hh.2.2 hm'.2
  have hm₀ : m z * ‖plaqueLift q F H z‖ ≤ (|C| * M + |C| * N) * R := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le (a z • F z) (b z • H z)) hm'.1).trans
    rw [mul_add,add_mul]
    exact add_le_add ha₁ hb₁
  have hd₀ : ‖fderiv ℝ (plaqueLift q F H) z‖ ≤ (2 * M + 2 * N) * R := by
    unfold plaqueLift
    rw [fderiv_add (ha.smul hf.1) (hb.smul hh.1),add_mul]
    exact (norm_add_le _ _).trans (add_le_add ha₂ hb₂)
  have hr : R^2 = plaqueMajorant Ω q z := Real.sq_sqrt (by unfold plaqueMajorant; positivity)
  exact (add_le_add (pow_le_pow_left₀ (mul_nonneg hm'.1 (norm_nonneg _)) hm₀ 2)
    (pow_le_pow_left₀ (norm_nonneg _) hd₀ 2)).trans_eq
    (by rw [mul_pow,mul_pow,hr,add_mul])

end Levi.CP2
