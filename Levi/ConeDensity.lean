import Levi.ConePoly
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform approximation by projective polynomial functions

The squared length on the cone raises the homogeneous degree without
changing the function on projective space. This makes the union of all
degrees an algebra. The real and imaginary parts of the entries of the
Hermitian projector already separate points in degree one.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open scoped ComplexConjugate

theorem hom_coord_re (i : Fin 3) : HomPoly 1 (fun v => (v i).re) :=
  HomPoly.linear (Complex.reCLM.comp (ContinuousLinearMap.proj i : Vec →L[ℝ] ℂ))

theorem hom_coord_im (i : Fin 3) : HomPoly 1 (fun v => (v i).im) :=
  HomPoly.linear (Complex.imCLM.comp (ContinuousLinearMap.proj i : Vec →L[ℝ] ℂ))

theorem hom_weight : HomPoly 2 weight := by
  have h (i : Fin 3) : HomPoly 2 (fun v => ‖v i‖ ^ 2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact ((hom_coord_re i).mul (hom_coord_re i)).add ((hom_coord_im i).mul (hom_coord_im i))
  unfold weight
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

namespace PolynomialAt
variable {m n : ℕ} {f g : P → ℝ}

theorem const_grade (n : ℕ) (c : ℝ) : PolynomialAt n (fun _ => c) := by
  have hw : PolynomialAt 1 (fun _ => 1) :=
    ⟨weight,hom_weight,fun _ _ => by rw [pow_one,mul_one]⟩
  induction n with
  | zero => exact ⟨_,HomPoly.const c,fun _ _ => by simp⟩
  | succ n ih => simpa only [mul_one] using ih.mul hw

theorem raiseGrade (hf : PolynomialAt n f) (k : ℕ) : PolynomialAt (n+k) f := by
  simpa only [mul_one] using hf.mul (const_grade k 1)

theorem add_grade (hf : PolynomialAt n f) (hg : PolynomialAt n g) :
    PolynomialAt n (fun x => f x + g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨_,hp.add hq,fun v hv => by simp only [he v hv,he' v hv,mul_add]⟩

theorem add_degrees (hf : PolynomialAt m f) (hg : PolynomialAt n g) :
    PolynomialAt (m+n) (fun x => f x + g x) :=
  (hf.raiseGrade n).add_grade (by rw [Nat.add_comm]; exact hg.raiseGrade m)

end PolynomialAt

private theorem weighted_entry {v : Vec} (hv : v ≠ 0) (i j : Fin 3) :
    (weight v : ℂ) * (point v).val i j = v i * conj (v j) := by
  rw [point_eq hv]
  exact mul_div_cancel₀ _ (weight_ne hv)

theorem polynomial_entry_re (i j : Fin 3) :
    PolynomialAt 1 (fun x => (x.val i j).re) := by
  refine ⟨_,((hom_coord_re i).mul (hom_coord_re j)).add
    ((hom_coord_im i).mul (hom_coord_im j)),?_⟩
  intro v hv
  simp only [pow_one,← Complex.re_ofReal_mul (weight v),weighted_entry hv]
  simp

theorem polynomial_entry_im (i j : Fin 3) :
    PolynomialAt 1 (fun x => (x.val i j).im) := by
  refine ⟨_,(HomPoly.scale (-1) ((hom_coord_re i).mul (hom_coord_im j))).add
    ((hom_coord_im i).mul (hom_coord_re j)),?_⟩
  intro v hv
  simp only [pow_one,← Complex.im_ofReal_mul (weight v),weighted_entry hv]
  simp

def polynomialAlgebra : Subalgebra ℝ C(P, ℝ) where
  carrier := {f | ∃ n, PolynomialAt n f}
  algebraMap_mem' c := ⟨0,PolynomialAt.const_grade 0 c⟩
  add_mem' := by
    rintro f g ⟨m,hf⟩ ⟨n,hg⟩
    exact ⟨m+n,hf.add_degrees hg⟩
  mul_mem' := by
    rintro f g ⟨m,hf⟩ ⟨n,hg⟩
    exact ⟨m+n,hf.mul hg⟩

theorem polynomial_separates : polynomialAlgebra.SeparatesPoints := by
  intro x y hxy
  by_contra h
  apply hxy
  apply Subtype.ext
  funext i j
  apply Complex.ext
  · exact by_contra fun hn => h ⟨_,⟨⟨_,Complex.continuous_re.comp (continuous_entry i j)⟩,
      ⟨1,polynomial_entry_re i j⟩,rfl⟩,hn⟩
  · exact by_contra fun hn => h ⟨_,⟨⟨_,Complex.continuous_im.comp (continuous_entry i j)⟩,
      ⟨1,polynomial_entry_im i j⟩,rfl⟩,hn⟩

/-- Continuous real functions on the projective plane can be uniformly
approximated in a single finite homogeneous degree. -/
theorem polynomial_dense (h : P → ℝ) (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : P → ℝ), PolynomialAt n f ∧ ∀ x, |f x - h x| < ε := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    polynomialAlgebra polynomial_separates h hh ε hε
  obtain ⟨n,hn⟩ := g.property
  exact ⟨n,g.val,hn,fun x => by simpa only [Real.norm_eq_abs] using hg x⟩

end Levi.CP2.ConeMetric
