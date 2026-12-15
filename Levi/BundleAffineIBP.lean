import Levi.BundleAffineD
import Levi.BundleSlope
import Levi.ClassicalPlaque

/-!
# Integration by parts with a Lipschitz cutoff in an affine chart

For each coefficient, the directional derivative of its product with
the cutoff has integral zero. Subtracting the four product derivatives
leaves only terms controlled by the local slope of the cutoff.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology MeasureTheory
open scoped ContDiff

def directions (m : Fin 3) : Set Vec :=
  {eps (m+1), Complex.I • eps (m+1), eps (m+2), Complex.I • eps (m+2)}

/-- Each differentiated product gives an integrable term of integral zero. -/
private def Estimate (c E f : PlanePair → ℝ) : Prop :=
  ∃ g : PlanePair → ℝ, Integrable g volume ∧ (∫ z, g z) = 0 ∧
    ∀ᵐ z ∂(volume : Measure PlanePair), |c z * f z - g z| ≤ E z

private theorem single_term {c E f : PlanePair → ℝ} (hc : LocallyLipschitz c)
    (hs : ∀ z ∈ tsupport c, ContDiffAt ℝ 1 f z)
    (hk : HasCompactSupport (fun z => c z * f z))
    (hb : ∀ z ∈ tsupport c, ‖fderiv ℝ c z‖ * |f z| ≤ E z)
    (hn : ∀ z, 0 ≤ E z) {u : PlanePair} (hu : ‖u‖ = 1) :
    Estimate c E (fun z => fderiv ℝ f z u) := by
  let T := interior {z | ContDiffAt ℝ 1 f z}
  have ht : tsupport c ⊆ T := fun z hz =>
    mem_interior_iff_mem_nhds.mpr ((hs z hz).eventually (by simp))
  have hd : ContDiffOn ℝ 1 f T := fun z hz =>
    (show ContDiffAt ℝ 1 f z from interior_subset hz).contDiffWithinAt
  have hl : LocallyLipschitz (fun z => c z * f z) := by
    simpa only [mul_comm] using
      Levi.Transverse.Plaque.lip_component isOpen_interior hd hc ht
  letI : Measure.IsAddHaarMeasure (volume : Measure PlanePair) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨hi,h0⟩ := integral_lip_direction volume hl hk u
  refine ⟨_,hi,h0,?_⟩
  filter_upwards [diff_ae hc] with z hz
  by_cases h : z ∈ tsupport c
  · rw [fderiv_mul hz ((hs z h).differentiableAt le_rfl)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hu' := (fderiv ℝ c z).le_opNorm u
    rw [hu,mul_one,Real.norm_eq_abs] at hu'
    rw [show c z * fderiv ℝ f z u - (c z * fderiv ℝ f z u + f z * fderiv ℝ c z u) =
      -(fderiv ℝ c z u * f z) by ring,abs_neg,abs_mul]
    exact (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans (hb z h)
  · have he := not_mem_tsupport_iff_eventuallyEq.mp h
    have hg : (fun y => c y * f y) =ᶠ[𝓝 z] (0 : PlanePair → ℝ) := by
      filter_upwards [he] with y hy
      simp [hy]
    simpa only [hg.fderiv_eq,fderiv_zero,ContinuousLinearMap.zero_apply,he.eq_of_nhds,
      Pi.zero_apply,zero_mul,sub_zero,abs_zero] using hn z

private theorem four_terms {c E f₁ f₂ f₃ f₄ : PlanePair → ℝ}
    (h₁ : Estimate c E f₁) (h₂ : Estimate c E f₂)
    (h₃ : Estimate c E f₃) (h₄ : Estimate c E f₄)
    (he : Integrable E volume)
    (hi : Integrable (fun z => c z * (f₁ z - f₂ z + f₃ z - f₄ z)) volume) :
    |∫ z, c z * (f₁ z - f₂ z + f₃ z - f₄ z)| ≤ 4 * ∫ z, E z := by
  obtain ⟨g₁,i₁,z₁,b₁⟩ := h₁
  obtain ⟨g₂,i₂,z₂,b₂⟩ := h₂
  obtain ⟨g₃,i₃,z₃,b₃⟩ := h₃
  obtain ⟨g₄,i₄,z₄,b₄⟩ := h₄
  let G := fun z => g₁ z - g₂ z + g₃ z - g₄ z
  let H := fun z => c z * (f₁ z - f₂ z + f₃ z - f₄ z)
  have ig : Integrable G volume := ((i₁.sub i₂).add i₃).sub i₄
  have zg : (∫ z, G z) = 0 := by
    unfold G
    rw [integral_sub ((i₁.sub' i₂).add'' i₃) i₄,integral_add (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂,z₁,z₂,z₃,z₄]
    ring
  have hb : ∀ᵐ z ∂(volume : Measure PlanePair), ‖H z - G z‖ ≤ 4 * E z := by
    filter_upwards [b₁,b₂,b₃,b₄] with z h₁ h₂ h₃ h₄
    simp only [Real.norm_eq_abs,abs_le] at h₁ h₂ h₃ h₄ ⊢
    unfold H G
    constructor <;> linarith
  have h := norm_integral_le_of_norm_le (he.const_mul 4) hb
  rw [integral_sub hi ig,zg,sub_zero,Real.norm_eq_abs,integral_const_mul] at h
  exact h

theorem affine_ibp (m : Fin 3) {X : Vec → Vec → Vec → Vec → ℂ}
    {c E : PlanePair → ℝ} (hc : LocallyLipschitz c)
    (hs : ∀ z ∈ tsupport c, ∀ p q r, ContDiffAt ℝ ∞ (fun v => X v p q r) (rep m z))
    (hk : ∀ p q r, HasCompactSupport (fun z => c z * (X (rep m z) p q r).re))
    (he : Integrable E volume)
    (hb : ∀ z ∈ tsupport c, ∀ p q r : Vec,
      p ∈ directions m → q ∈ directions m → r ∈ directions m →
      ‖fderiv ℝ c z‖ * ‖X (rep m z) p q r‖ ≤ E z)
    (hn : ∀ z, 0 ≤ E z)
    (hi : Integrable (fun z => c z * coordDiv m X z) volume) :
    |∫ z, c z * coordDiv m X z| ≤ 4 * ∫ z, E z := by
  have entry {p q r : Vec} (hp : p ∈ directions m) (hq : q ∈ directions m)
      (hr : r ∈ directions m) {u : PlanePair} (hu : ‖u‖ = 1) :
      Estimate c E (fun z => fderiv ℝ (fun y => (X (rep m y) p q r).re) z u) := by
    refine single_term hc ?_ (hk p q r) ?_ hn hu
    · intro z hz
      exact Complex.reCLM.contDiff.contDiffAt.comp z
        (((hs z hz p q r).of_le (by simp)).comp z
          ((rep_analytic m z).contDiffAt.restrict_scalars ℝ))
    · intro z hz
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)).trans
        (hb z hz p q r hp hq hr)
  have h₁ : eps (m+1) ∈ directions m := by simp [directions]
  have h₂ : Complex.I • eps (m+1) ∈ directions m := by simp [directions]
  have h₃ : eps (m+2) ∈ directions m := by simp [directions]
  have h₄ : Complex.I • eps (m+2) ∈ directions m := by simp [directions]
  exact four_terms
    (entry h₂ h₃ h₄ (u := (1,0)) (by simp [Prod.norm_def]))
    (entry h₁ h₃ h₄ (u := (Complex.I,0)) (by simp [Prod.norm_def]))
    (entry h₁ h₂ h₄ (u := (0,1)) (by simp [Prod.norm_def]))
    (entry h₁ h₂ h₃ (u := (0,Complex.I)) (by simp [Prod.norm_def])) he hi

end Levi.CP2.Bundle
