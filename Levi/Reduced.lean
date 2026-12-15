import Levi.Least
import Levi.Isolated

/-!
# Reduced forms and isolated singularities

A finite projective set misses a projective line. A common factor of a
nonzero homogeneous triple is homogeneous and, if nonconstant, its zero
set meets every line. With elimination in the other direction this
characterizes reduction by finiteness of the singular set.
-/

noncomputable section
namespace Levi.CP2
open Set MvPolynomial Levi.FlowBox
variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- Avoid finitely many points with one linear equation. -/
theorem avoid_finite (hk : K.Finite) :
    ∃ L : Vec →L[ℂ] ℂ, ∀ v ∈ cone K, L v ≠ 0 := by
  classical
  letI := hk.fintype
  choose w hw hwp using fun p : K => mk_surjective p.val
  let g (p : K) : MvPolynomial (Fin 3) ℂ := ∑ i, X i * C (w p i)
  have hg (p : K) : g p ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := nonzero_coord (hw p)
    have h := congrArg (eval (Pi.single i 1)) he
    exact hi (by simpa [g,Pi.single_apply] using h)
  obtain ⟨u,hu⟩ : ∃ u : Vec, eval u (∏ p : K, g p) ≠ 0 := by
    by_contra hn
    apply Finset.prod_ne_zero_iff.mpr (fun p (_ : p ∈ Finset.univ) => hg p)
    apply MvPolynomial.funext
    intro u
    rw [map_zero]
    exact by_contra fun hnu => hn ⟨u,hnu⟩
  rw [map_prod] at hu
  let L : Vec →L[ℂ] ℂ := ∑ i : Fin 3, u i • (ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ)
  have hL (p : K) : L (w p) ≠ 0 := by
    have ht : eval u (g p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hu p (Finset.mem_univ p)
    simpa [g,L,ContinuousLinearMap.sum_apply] using ht
  refine ⟨L, ?_⟩
  rintro v ⟨hv,hp⟩
  let p : K := ⟨mk v hv,hp⟩
  obtain ⟨c,hc,e⟩ := (mk_eq_iff (hw p) hv).mp (hwp p)
  rw [e,map_smul,smul_eq_mul]
  exact mul_ne_zero hc (hL p)

theorem Presents.reduced_of_finite (h : Presents F B)
    (hfin : B.atlas.singular.Finite) : F.Reduced := by
  obtain ⟨L,hL⟩ := avoid_finite hfin
  have hreg (v : Vec) (hv : v ≠ 0) (hl : L v = 0) : F.A v ≠ 0 := by
    apply (h.regular v hv).mp
    by_contra hn
    exact hL v ⟨hv,hn⟩ hl
  obtain ⟨_,y,_,hy,ny,_⟩ := Levi.LineZero.line_vectors L
  obtain ⟨i,hi⟩ := nonzero_coord (hreg y ny hy)
  intro H hdiv
  obtain ⟨Q,hQ⟩ := hdiv i
  have hn : H * Q ≠ 0 := by
    intro hz
    apply hi
    rw [← F.eval_coeff, hQ, hz, map_zero]
  have hom (c : ℂ) (v : Vec) : eval (c • v) (H*Q) = c ^ (d+1) * eval v (H*Q) := by
    rw [← hQ,F.eval_coeff,F.eval_coeff,F.hom]
  obtain ⟨r,_,_,hh,_⟩ := Least.homogeneous_factors hn hom
  cases r with
  | zero => exact Least.unit_of_degree_zero (left_ne_zero_of_mul hn) hh
  | succ m =>
    obtain ⟨v,hv,hl,hz⟩ := Levi.LineZero.homogeneous_zero (fun v => eval v H)
      (fun v => (Levi.EntirePolynomial.eval_analyticAt H v).differentiableAt) hh L
    exfalso
    apply hreg v hv hl
    funext j
    obtain ⟨R,hR⟩ := hdiv j
    rw [← F.eval_coeff,hR,map_mul,hz,zero_mul,Pi.zero_apply]

theorem Presents.finite_singular_iff (h : Presents F B) :
    B.atlas.singular.Finite ↔ F.Reduced :=
  ⟨h.reduced_of_finite, h.finite_singular⟩

end Levi.CP2
