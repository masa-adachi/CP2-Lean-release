import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Elimination in a pair of relatively prime equations

For each coordinate projection to two variables we exhibit a nonzero
polynomial vanishing on the projected common zero set. We pass to the
fraction field of the retained variables, apply Bézout in one univariate
polynomial ring, and clear denominators.
-/

noncomputable section
namespace Levi.Elimination

section Fraction
open Polynomial
open scoped nonZeroDivisors

variable (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K]

private theorem clear_pair (u v : K[X]) :
    ∃ c : R, c ≠ 0 ∧ ∃ U V : R[X],
      U.map (algebraMap R K) = C (algebraMap R K c) * u ∧
      V.map (algebraMap R K) = C (algebraMap R K c) * v := by
  obtain ⟨a, ha⟩ := IsLocalization.integerNormalization_map_to_map R⁰ u
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map R⁰ v
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  refine ⟨(a : R) * b, mul_ne_zero (nonZeroDivisors.ne_zero a.property)
    (nonZeroDivisors.ne_zero b.property), C (b : R) * IsLocalization.integerNormalization R⁰ u,
    C (a : R) * IsLocalization.integerNormalization R⁰ v, ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_C, ha, _root_.map_mul, C_mul]
    ring
  · rw [Polynomial.map_mul, Polynomial.map_C, hb, _root_.map_mul, C_mul]
    ring

variable [DecompositionMonoid R[X]] {P Q : R[X]}

/-- If two polynomials are relatively prime before extending scalars,
they have no common nonunit factor over the fraction field. -/
theorem coprime_map (h : IsRelPrime P Q) :
    IsCoprime (P.map (algebraMap R K)) (Q.map (algebraMap R K)) := by
  apply IsRelPrime.isCoprime
  let f := Polynomial.mapRingHom (algebraMap R K)
  have hf : Function.Injective f := Polynomial.map_injective _ (IsFractionRing.injective R K)
  intro t ht ht'
  change t ∣ f P at ht
  change t ∣ f Q at ht'
  by_cases hP : P = 0
  · have hu := h.symm.isUnit_of_dvd (show Q ∣ P by rw [hP]; exact dvd_zero _)
    exact isUnit_of_dvd_unit ht' (hu.map f)
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv⟩ := ht'
  obtain ⟨a,ha,U,V,hU,hV⟩ := clear_pair R K u v
  let c := C (algebraMap R K a)
  change f U = c * u at hU
  change f V = c * v at hV
  have he : P * V = Q * U := by
    apply hf
    rw [_root_.map_mul, _root_.map_mul, hu, hv, hU, hV]
    ring
  have hd := h.dvd_of_dvd_mul_left (show P ∣ Q * U from ⟨V, he.symm⟩)
  have hv' := _root_.map_dvd f hd
  rw [hu,hU] at hv'
  have hu' : u ≠ 0 := by
    intro hz
    apply hP
    apply hf
    rw [map_zero, hu, hz, mul_zero]
  have hunit : IsUnit c := (isUnit_iff_ne_zero.mpr
    (show algebraMap R K a ≠ 0 by rwa [Ne, IsFractionRing.to_map_eq_zero_iff])).map C
  exact isUnit_of_dvd_unit ((mul_dvd_mul_iff_right hu').mp hv') hunit

theorem constant_combination (h : IsRelPrime P Q) :
    ∃ a : R, a ≠ 0 ∧ ∃ U V : R[X], U * P + V * Q = C a := by
  let f := Polynomial.mapRingHom (algebraMap R (FractionRing R))
  have hf : Function.Injective f := Polynomial.map_injective _ (IsFractionRing.injective R _)
  obtain ⟨u,v,huv⟩ := coprime_map R (FractionRing R) h
  change u * f P + v * f Q = 1 at huv
  obtain ⟨a,ha,U,V,hU,hV⟩ := clear_pair R (FractionRing R) u v
  refine ⟨a,ha,U,V,hf ?_⟩
  rw [_root_.map_add, _root_.map_mul, _root_.map_mul]
  change f U = _ at hU
  change f V = _ at hV
  rw [hU, hV, mul_assoc, mul_assoc, ← mul_add, huv, mul_one]
  exact (Polynomial.map_C _).symm

end Fraction

section Evaluation
open MvPolynomial

private theorem rel_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {p q : R} (h : IsRelPrime p q) : IsRelPrime (e p) (e q) := by
  intro z hp hq
  have hp' : e.symm z ∣ p := by simpa using map_dvd e.symm hp
  have hq' : e.symm z ∣ q := by simpa using map_dvd e.symm hq
  simpa using (h hp' hq').map e

theorem eliminate_first {P Q : MvPolynomial (Fin 3) ℂ} (h : IsRelPrime P Q) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ v : Fin 3 → ℂ,
      eval v P = 0 → eval v Q = 0 → eval (Fin.tail v) H = 0 := by
  let e := finSuccEquiv ℂ 2
  have he : IsRelPrime (e P) (e Q) := rel_equiv e.toRingEquiv h
  obtain ⟨H,hH,U,V,huv⟩ := constant_combination _ he
  refine ⟨H,hH,?_⟩
  intro v hp hq
  let f := (Polynomial.evalRingHom (v 0)).comp (Polynomial.mapRingHom (eval (Fin.tail v)))
  have hf (p) : f (e p) = eval v p := by
    simpa only [Fin.cons_self_tail] using (eval_eq_eval_mv_eval' (Fin.tail v) (v 0) p).symm
  have hd := congrArg f huv
  rw [map_add, map_mul, map_mul, hf, hf, hp, hq, mul_zero, mul_zero, add_zero] at hd
  simpa [f] using hd.symm

/-- Two relatively prime equations in three variables impose a
nontrivial relation on each choice of two coordinate variables. -/
theorem eliminate {P Q : MvPolynomial (Fin 3) ℂ} (h : IsRelPrime P Q)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ v : Fin 3 → ℂ,
      eval v P = 0 → eval v Q = 0 → eval ![v i, v j] H = 0 := by
  let s := Equiv.swap i 1
  let e := s.trans (Equiv.swap (s j) 2)
  have hsi : s i = 1 := Equiv.swap_apply_left _ _
  have hsj : 1 ≠ s j := by rw [← hsi]; exact s.injective.ne hij
  have hei : e i = 1 := by
    rw [Equiv.trans_apply, hsi, Equiv.swap_apply_of_ne_of_ne hsj (by decide)]
  have hej : e j = 2 := Equiv.swap_apply_left _ _
  have hh : IsRelPrime (rename e P) (rename e Q) :=
    rel_equiv (renameEquiv ℂ e).toRingEquiv h
  obtain ⟨H,hH,hh'⟩ := eliminate_first hh
  refine ⟨H,hH,?_⟩
  intro v hp hq
  have ht : Fin.tail (v ∘ e.symm) = ![v i,v j] := by
    funext k
    fin_cases k
    · change v (e.symm 1) = v i
      rw [← hei, Equiv.symm_apply_apply]
    · change v (e.symm 2) = v j
      rw [← hej, Equiv.symm_apply_apply]
  rw [← ht]
  apply hh'
  · simpa [eval_rename,Function.comp_def] using hp
  · simpa [eval_rename,Function.comp_def] using hq

end Evaluation
end Levi.Elimination
