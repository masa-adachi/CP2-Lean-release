import Levi.Interpolation
import Levi.Elimination

/-!
# A finite-intersection criterion on the projective plane

This argument uses elimination and interpolation. Neither equation has
to be homogeneous, because vanishing is required on the entire cone.
No multiplicity formula is needed.
-/
noncomputable section
namespace Levi.CP2
open MvPolynomial
variable {K : Set P} {G H : MvPolynomial (Fin 3) ℂ}

/-- A cone over an infinite projective set cannot lie in the common zero
locus of two relatively prime polynomials in three variables. -/
theorem finite_common_zeros (cop : IsRelPrime G H)
    (hg : ∀ v ∈ cone K, eval v G = 0) (hh : ∀ v ∈ cone K, eval v H = 0) :
    K.Finite := by
  by_contra hi
  obtain ⟨i,j,hij,hd⟩ := dense_projection_of_infinite hi
  obtain ⟨Q,hQ,hq⟩ := Levi.Elimination.eliminate cop i j hij
  exact hQ (hd Q fun v hv => hq v (hg v hv) (hh v hv))

/-- Every polynomial vanishing on this cone is divisible by any one
irreducible equation for the cone. -/
theorem HasDiscs.principal (hK : HasDiscs K) (hne : K.Nonempty)
    {G H : MvPolynomial (Fin 3) ℂ} (hir : Irreducible G)
    (hg : ∀ v ∈ cone K, eval v G = 0) (hh : ∀ v ∈ cone K, eval v H = 0) :
    G ∣ H := by
  exact hir.dvd_or_isRelPrime.resolve_right fun cop =>
    hK.infinite hne (finite_common_zeros cop hg hh)

end Levi.CP2
