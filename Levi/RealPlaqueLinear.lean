import Levi.LineGerm

/-!
# Complex coordinates on a real plaque

The real tangent of a plaque can be parametrized arbitrarily. Invariance
of the tangent image under multiplication by i lets us choose one complex
coordinate as a new parameter. After this change the derivative is
complex linear, with no assumption on the initial real parametrization.
-/
noncomputable section
namespace Levi.CP2.RealPlaquePatch

def Stable (T : ℂ →L[ℝ] D₂) : Prop :=
  ∀ v : ℂ, ∃ w : ℂ, T w = Complex.I • T v

variable {T : ℂ →L[ℝ] D₂}

theorem Stable.smul (h : Stable T) (a v : ℂ) :
    ∃ w, T w = a • T v := by
  obtain ⟨u,hu⟩ := h v
  refine ⟨a.re • v + a.im • u,?_⟩
  rw [map_add,map_smul,map_smul,hu]
  simpa only [add_smul,mul_smul,Complex.coe_smul] using
    congrArg (fun z : ℂ => z • T v) (Complex.re_add_im a)

private theorem injective_projection (l : D₂ →L[ℂ] ℂ)
    (hs : Function.Surjective (fun z => l (T z))) :
    Function.Injective (fun z => l (T z)) :=
  (LinearMap.injective_iff_surjective
    (f := ((l.restrictScalars ℝ).comp T).toLinearMap)).mpr hs

theorem projection (h : Stable T) (hi : Function.Injective T) :
    ∃ l : D₂ →L[ℂ] ℂ, Function.Injective (fun z => l (T z)) := by
  have hT : T 1 ≠ 0 := fun hz => one_ne_zero (hi (hz.trans (map_zero T).symm))
  have hL : ∃ l : D₂ →L[ℂ] ℂ, l (T 1) ≠ 0 := by
    by_cases h₁ : (T 1).1 = 0
    · exact ⟨ContinuousLinearMap.snd ℂ ℂ ℂ,fun h₂ => hT (Prod.ext h₁ h₂)⟩
    · exact ⟨ContinuousLinearMap.fst ℂ ℂ ℂ,h₁⟩
  obtain ⟨l,hl⟩ := hL
  refine ⟨l,injective_projection l ?_⟩
  intro a
  obtain ⟨w,hw⟩ := h.smul (a / l (T 1)) 1
  refine ⟨w,?_⟩
  change l (T w) = a
  rw [hw,map_smul,smul_eq_mul,div_mul_cancel₀ _ hl]

theorem diff {f : ℂ → D₂} {z : ℂ} {A : ℂ →L[ℝ] ℂ}
    (l : D₂ →L[ℂ] ℂ) (h : Stable T) (hd : HasFDerivAt f (T.comp A) z)
    (hi : ∀ v, l (T (A v)) = v) : DifferentiableAt ℂ f z := by
  have hin := injective_projection (T := T) l (fun v => ⟨A v,hi v⟩)
  have hlin (v : ℂ) : v • T (A 1) = T (A v) := by
    obtain ⟨w,hw⟩ := h.smul v (A 1)
    have he : w = A v := by
      apply hin
      change l (T w) = l (T (A v))
      rw [hw,map_smul,hi,hi,smul_eq_mul,mul_one]
    exact hw.symm.trans (congrArg T he)
  have hf : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ (T (A 1))) z := by
    apply hasFDerivAt_of_restrictScalars ℝ hd
    exact ContinuousLinearMap.ext hlin
  exact hf.differentiableAt

end Levi.CP2.RealPlaquePatch
