import Levi.PolynomialZero
import Levi.EntirePolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A singularity of every projective foliation in the plane

The only data here are the entire coordinate coefficients, their common
weight and the Euler relation. Neither a nonempty singular set nor a
cohomological formula for the normal bundle is an input.
-/

noncomputable section
namespace Levi.EntireZero
open MvPolynomial

theorem singular {d : ℕ} (A : (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (hA : ∀ j, Differentiable ℂ (fun v => A v j))
    (hhom : ∀ (c : ℂ) v j, A (c • v) j = c ^ (d+1) * A v j)
    (heuler : ∀ v, (∑ j, A v j * v j) = 0) :
    ∃ v, v ≠ 0 ∧ A v = 0 := by
  have hp (j : Fin 3) : ∃ P : MvPolynomial (Fin 3) ℂ, ∀ v, eval v P = A v j :=
    EntirePolynomial.exists_eval _ (hA j) (fun c v => hhom c v j)
  choose P hP using hp
  have he (v : Fin 3 → ℂ) : ∑ j, eval v (P j) * v j = 0 := by
    simpa only [hP] using heuler v
  obtain ⟨v,hv,heq⟩ := PolynomialZero.singular P he
  refine ⟨v,hv,?_⟩
  funext j
  exact (hP j v).symm.trans (congrFun heq j)

end Levi.EntireZero
