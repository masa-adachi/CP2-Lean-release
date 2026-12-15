import Levi.Bezout
import Levi.ProjectiveFoliation
import Levi.EntirePolynomial

/-!
# The singular locus of a reduced form is finite

A common nonunit factor of a triple need not be detectable just by asking
whether two of its entries have a common nonunit factor. We split off a
greatest common divisor of the first two entries. The two resulting pairs
are relatively prime. Their elimination polynomials can be multiplied
before evaluating on a cone, without a homogeneity assumption on either
factor of the greatest common divisor decomposition.
-/

noncomputable section
namespace Levi.CP2
open MvPolynomial Set Levi.FlowBox
variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- A triple of polynomials with no common factor cannot vanish on the
cone over an infinite projective set. -/
theorem finite_triple_zeros (A : Fin 3 → MvPolynomial (Fin 3) ℂ)
    (h : ∀ H, (∀ i, H ∣ A i) → IsUnit H)
    (hz : ∀ v ∈ cone K, ∀ i, eval v (A i) = 0) : K.Finite := by
  letI := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 3) ℂ)
  let D := gcd (A 0) (A 1)
  obtain ⟨p,q,hp,hq,hpq⟩ := extract_gcd (A 0) (A 1)
  have hd : IsRelPrime D (A 2) := by
    intro G hG hG'
    apply h
    intro k
    fin_cases k
    · exact dvd_trans hG (gcd_dvd_left _ _)
    · exact dvd_trans hG (gcd_dvd_right _ _)
    · exact hG'
  by_contra hi
  obtain ⟨i,j,hij,hij'⟩ := dense_projection_of_infinite hi
  obtain ⟨g,hg,hg'⟩ := Levi.Elimination.eliminate hd i j hij
  obtain ⟨f,hf,hf'⟩ := Levi.Elimination.eliminate (gcd_isUnit_iff_isRelPrime.mp hpq) i j hij
  apply mul_ne_zero hf hg
  apply hij'
  intro v hv
  rw [map_mul]
  by_cases he : eval v D = 0
  · rw [hg' v he (hz v hv 2),mul_zero]
  · have h₀ := hz v hv 0
    have h₁ := hz v hv 1
    rw [hp,map_mul] at h₀
    rw [hq,map_mul] at h₁
    rw [hf' v ((mul_eq_zero.mp h₀).resolve_left he) ((mul_eq_zero.mp h₁).resolve_left he),
      zero_mul]

/-- The polynomial representing a coordinate coefficient. -/
def Form.coeff (F : Form d) (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  (Levi.EntirePolynomial.exists_eval _ (F.entire i)
    (d := d+1) (fun c v => F.hom c v i)).choose

theorem Form.eval_coeff (F : Form d) (i : Fin 3) (v : Vec) :
    eval v (F.coeff i) = F.A v i :=
  (Levi.EntirePolynomial.exists_eval _ (F.entire i)
    (d := d+1) (fun c v => F.hom c v i)).choose_spec v

/-- The three coefficients have no common nonunit divisor. -/
def Form.Reduced (F : Form d) : Prop :=
  ∀ H, (∀ i, H ∣ F.coeff i) → IsUnit H

/-- In a reduced homogeneous presentation all singularities are isolated,
with no dynamical assumptions. -/
theorem Presents.finite_singular (h : Presents F B) (hred : F.Reduced) :
    B.atlas.singular.Finite := by
  apply finite_triple_zeros F.coeff hred
  rintro v ⟨hv,hp⟩ i
  have he : F.A v = 0 := by_contra fun hn => hp ((h.regular v hv).mpr hn)
  rw [F.eval_coeff, he, Pi.zero_apply]

end Levi.CP2
