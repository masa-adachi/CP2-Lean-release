import Levi.StraightDefs
import Levi.ReducedExtension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Analyticity of the affine vector field on continuous paths

A coordinate of the normalised representative is constant or one of the
two continuous linear projections. Polynomial evaluation in the Banach
algebra of complex-valued paths therefore preserves analyticity.
-/
noncomputable section
namespace Levi.CP2.Bundle
open scoped unitInterval

variable {d : ℕ}

theorem vector_cont (F : Form d) (i : Fin 3) : Continuous (vector F i) :=
  ((F.entire (i+2)).continuous.comp (continuous_rep i)).prodMk
    ((F.entire (i+1)).continuous.comp (continuous_rep i)).neg

theorem vector_ne_iff (F : Form d) (i : Fin 3) (x : PlanePair) :
    vector F i x ≠ 0 ↔ F.A (rep i x) ≠ 0 := by
  apply not_congr
  rw [← Form.affinePair_zero_iff]
  simp [vector,Form.affinePair,Prod.ext_iff,and_comm]

private theorem path_coord (i j : Fin 3) (u : Paths) :
    ∃ f : Paths → C(I, ℂ), AnalyticAt ℂ f u ∧
      ∀ v : Paths, ∀ t : I, f v t = rep i (v t) j := by
  have h : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rcases h i j with rfl|rfl|rfl
  · exact ⟨fun _ => 1,analyticAt_const,fun v t => (rep_self _ _).symm⟩
  · let T := (ContinuousLinearMap.fst ℂ ℂ ℂ).compLeftContinuousCompact I
    exact ⟨T,T.analyticAt _,fun v t => (rep_first _ _).symm⟩
  · let T := (ContinuousLinearMap.snd ℂ ℂ ℂ).compLeftContinuousCompact I
    exact ⟨T,T.analyticAt _,fun v t => (rep_second _ _).symm⟩

private theorem path_polynomial (P : MvPolynomial (Fin 3) ℂ) (i : Fin 3) (u : Paths) :
    ∃ f : Paths → C(I, ℂ), AnalyticAt ℂ f u ∧
      ∀ v : Paths, ∀ t : I, f v t = MvPolynomial.eval (rep i (v t)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => ContinuousMap.const I a,analyticAt_const,?_⟩
    intro v t
    rw [MvPolynomial.eval_C]
    rfl
  | add P Q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := hq
    refine ⟨_,hf.add hg,?_⟩
    intro v t
    simp only [Pi.add_apply,ContinuousMap.add_apply,ef,eg,map_add]
  | mul_X P j hp =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := path_coord i j u
    refine ⟨_,hf.mul hg,?_⟩
    intro v t
    simp only [Pi.mul_apply,ContinuousMap.mul_apply,ef,eg,map_mul,MvPolynomial.eval_X]

theorem pathField_analytic (F : Form d) (i : Fin 3) (u : Paths) :
    AnalyticAt ℂ (pathField (vector F i) (vector_cont F i)) u := by
  obtain ⟨f,hf,ef⟩ := path_polynomial (F.coeff (i+2)) i u
  obtain ⟨g,hg,eg⟩ := path_polynomial (F.coeff (i+1)) i u
  let T := (ContinuousLinearMap.inl ℂ ℂ ℂ).compLeftContinuousCompact I
  let S := (ContinuousLinearMap.inr ℂ ℂ ℂ).compLeftContinuousCompact I
  have he : pathField (vector F i) (vector_cont F i) =
      fun v => T (f v) - S (g v) := by
    funext v
    apply ContinuousMap.ext
    intro t
    change vector F i (v t) = (f v t,0) - (0,g v t)
    simp [vector,ef,eg,F.eval_coeff]
  rw [he]
  exact ((T.analyticAt _).comp hf).sub ((S.analyticAt _).comp hg)

end Levi.CP2.Bundle
