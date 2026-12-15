import Levi.Projective
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous polynomials from diagonal Taylor coefficients

Expand every argument of the multilinear map in the standard basis.
Each term uses one coordinate variable for every slot, so the polynomial
has the prescribed homogeneous degree without any symmetry assumption.
-/

noncomputable section
namespace Levi.CP2
open MvPolynomial

theorem exists_taylorPolynomial {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => Vec) ℂ) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsHomogeneous n ∧
      ∀ x : Vec, MvPolynomial.eval x P = p (fun _ => x) := by
  let e (i : Fin 3) : Vec := Pi.single i 1
  refine ⟨∑ r : Fin n → Fin 3, C (p (fun i => e (r i))) * ∏ i, X (r i),?_,?_⟩
  · apply IsHomogeneous.sum
    intro r _
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ (fun i => X (r i)) (fun _ => 1)
      (fun i _ => isHomogeneous_X ℂ (r i))
  · intro x
    have hx : x = ∑ j, x j • e j := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    have he := p.map_sum (α := fun _ => Fin 3) (fun _ j => x j • e j)
    simp only [← hx] at he
    rw [he,map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,eval_C,map_prod,p.map_smul_univ (fun i => x (r i)) (fun i => e (r i))]
    simp only [eval_X,smul_eq_mul,mul_comm]

end Levi.CP2
