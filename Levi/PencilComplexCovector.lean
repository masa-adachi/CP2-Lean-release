import Levi.PencilDefining
import Mathlib.Analysis.NormedSpace.Extend
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # A real analytic complex conormal from a defining equation -/

noncomputable section
namespace Levi.ConePencil

/-- The complex-linear covector dr − i dr ∘ J is nonzero where dr is
nonzero and kills each complex direction tangent to the real level. -/
theorem complexCovector {r : ℂ × ℂ → ℝ} {p : ℂ × ℂ}
    (hr : AnalyticAt ℝ r p) (hn : fderiv ℝ r p ≠ 0) :
    ∃ u v : ℂ × ℂ → ℂ, AnalyticAt ℝ u p ∧ AnalyticAt ℝ v p ∧
      (u p ≠ 0 ∨ v p ≠ 0) ∧ ∀ (z e : ℂ × ℂ), fderiv ℝ r z e = 0 →
        fderiv ℝ r z (Complex.I • e) = 0 → e.1 * u z + e.2 * v z = 0 := by
  let A := fun z => ((fderiv ℝ r z).extendTo𝕜' : (ℂ × ℂ) →L[ℂ] ℂ)
  have hd (v : ℂ × ℂ) : AnalyticAt ℝ (fun z => (fderiv ℝ r z v : ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hr.fderiv)
  have ha (v : ℂ × ℂ) : AnalyticAt ℝ (fun z => A z v) p :=
    (hd v).sub (analyticAt_const.mul (hd (Complex.I • v)))
  have he (z e : ℂ × ℂ) : e.1 * A z (1,0) + e.2 * A z (0,1) = A z e := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    simp
  refine ⟨fun z => A z (1,0),fun z => A z (0,1),ha _,ha _,?_,?_⟩
  · by_contra! h
    have h₀ : A p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [← he,h.1,h.2]
      simp
    have h' := congrArg norm h₀
    simp [A,hn] at h'
  · intro z e h h'
    rw [he]
    simp [A,ContinuousLinearMap.extendTo𝕜'_apply,h,h']

end Levi.ConePencil
