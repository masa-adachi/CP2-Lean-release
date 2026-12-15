import Levi.JForm
import Levi.Reduced
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Singularities and reduction of the Jouanolou form

All projective zeros are in the last affine chart. The first coordinate
is a root of unity of order dividing d²+d+1, and the second coordinate
is determined by the first. These identities hold for all natural d.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {d : ℕ} {v : Vec}

/-- There are no singularities on the last coordinate hyperplane. -/
theorem regular_infinity (d : ℕ) (hv : v ≠ 0) (hz : v 2 = 0) : (form d).A v ≠ 0 := by
  intro h
  have ha := congrFun h 1
  have hb := congrFun h 2
  change v 2 * v 1 ^ d - v 0 * v 0 ^ d = 0 at ha
  change v 0 * v 2 ^ d - v 1 * v 1 ^ d = 0 at hb
  have hx : v 0 = 0 := by
    apply pow_eq_zero (n := d+1)
    rw [pow_succ']
    exact (sub_eq_zero.mp ha).symm.trans (by rw [hz,zero_mul])
  have hy : v 1 = 0 := by
    apply pow_eq_zero (n := d+1)
    rw [pow_succ']
    exact (sub_eq_zero.mp hb).symm.trans (by rw [hx,zero_mul])
  apply hv
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- The equations in the chart z=1 have a single free root of unity. -/
theorem affine_zero (d : ℕ) (x y : ℂ) :
    (form d).A ![x,y,1] = 0 ↔ x ^ (d^2+d+1) = 1 ∧ y = (x^d)⁻¹ := by
  constructor
  · intro h
    have ha := congrFun h 0
    have hb := congrFun h 1
    change y * x^d - 1 * 1^d = 0 at ha
    change 1 * y^d - x * x^d = 0 at hb
    rw [one_pow,one_mul] at ha
    rw [one_mul] at hb
    refine ⟨?_,eq_inv_of_mul_eq_one_left (sub_eq_zero.mp ha)⟩
    calc
      x ^ (d^2+d+1) = x ^ (d+1) * (x^d)^d := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      _ = (y * x^d)^d := by rw [pow_succ',← sub_eq_zero.mp hb,mul_pow]
      _ = 1 := by rw [sub_eq_zero.mp ha,one_pow]
  · rintro ⟨hx,rfl⟩
    have he : (x ^ d)^d * (x * x^d) = 1 := by
      rw [← pow_mul,← pow_succ',← pow_add, ← pow_two, ← add_assoc,hx]
    have hz : x^d ≠ 0 := by
      intro h
      rw [h,mul_zero,mul_zero] at he
      exact zero_ne_one he
    apply zero_of_radial (a := x^d)
    funext i
    fin_cases i
    · change ((x ^ d)⁻¹)^d = x^d * x
      rw [inv_pow,mul_comm,inv_eq_of_mul_eq_one_right he]
    · change (1:ℂ)^d = x^d * (x^d)⁻¹
      rw [one_pow,mul_inv_cancel₀ hz]
    · change x^d = x^d * 1
      rw [mul_one]

def singularPoint (d : ℕ) (x : ℂ) : P := point ![x,(x^d)⁻¹,1]

private theorem affine_ne (x y : ℂ) : (![x,y,1] : Vec) ≠ 0 :=
  nonzero_of_coord (i := 2) one_ne_zero

theorem singularPoint_injective (d : ℕ) : Function.Injective (singularPoint d) := by
  intro x y h
  unfold singularPoint at h
  rw [point_eq (affine_ne _ _),point_eq (affine_ne _ _)] at h
  obtain ⟨c,_,hc⟩ := (mk_eq_iff _ _).mp h
  have h2 : (1:ℂ) = c * 1 := congrFun hc 2
  rw [mul_one] at h2
  have h0 : y = c * x := congrFun hc 0
  rw [← h2,one_mul] at h0
  exact h0.symm

theorem singular_iff {p : P} (h : Presents (form d) B) :
    p ∈ B.atlas.singular ↔ ∃ x : ℂ, x ^ (d^2+d+1) = 1 ∧ singularPoint d x = p := by
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩ := mk_surjective p
    have hz : (form d).A v = 0 := by_contra fun he => hp ((h.regular v hv).mpr he)
    have h2 : v 2 ≠ 0 := fun he => regular_infinity d hv he hz
    let x := (v 2)⁻¹ * v 0
    let y := (v 2)⁻¹ * v 1
    have heq : (![x,y,1] : Vec) = (v 2)⁻¹ • v := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact (inv_mul_cancel₀ h2).symm
    have ha : (form d).A ![x,y,1] = 0 := by
      rw [heq]
      funext i
      rw [(form d).hom,hz,Pi.zero_apply,mul_zero]
    obtain ⟨hx,hy⟩ := (affine_zero d x y).mp ha
    refine ⟨x,hx,?_⟩
    unfold singularPoint
    rw [← hy,point_eq (affine_ne x y),eq_comm,mk_eq_iff]
    exact ⟨_,inv_ne_zero h2,heq⟩
  · rintro ⟨x,hx,rfl⟩
    unfold singularPoint
    rw [point_eq (affine_ne _ _)]
    intro hp
    exact (h.regular _ (affine_ne _ _)).mp hp ((affine_zero _ _ _).mpr ⟨hx,rfl⟩)

theorem singular_eq (h : Presents (form d) B) :
    B.atlas.singular = singularPoint d '' (Polynomial.nthRootsFinset (d^2+d+1) (1 : ℂ) : Set ℂ) := by
  ext p
  simp only [singular_iff h,mem_image,Finset.mem_coe,
    Polynomial.mem_nthRootsFinset (Nat.succ_pos (d^2+d))]

theorem finite_singular (h : Presents (form d) B) : B.atlas.singular.Finite := by
  rw [singular_eq h]
  exact (Finset.finite_toSet _).image _

theorem reduced (h : Presents (form d) B) : (form d).Reduced :=
  h.reduced_of_finite (finite_singular h)

/-- The number of distinct singular points, without multiplicities. -/
theorem singular_ncard (h : Presents (form d) B) : B.atlas.singular.ncard = d^2+d+1 := by
  rw [singular_eq h,ncard_image_of_injective _ (singularPoint_injective d),ncard_coe_Finset]
  exact (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero (d^2+d))).card_nthRootsFinset

open MvPolynomial in
/-- Reduction is also a property of the coefficients alone. No
compatible atlas is required for this proof. -/
theorem form_reduced (d : ℕ) : (form d).Reduced := by
  let y : Vec := ![1,0,0]
  have hy : y ≠ 0 := nonzero_of_coord (i := 0) one_ne_zero
  obtain ⟨i,hi⟩ := nonzero_coord (regular_infinity d hy rfl)
  intro H hdiv
  obtain ⟨Q,hQ⟩ := hdiv i
  have hn : H * Q ≠ 0 := by
    intro hz
    apply hi
    rw [← (form d).eval_coeff, hQ, hz, map_zero]
  have hom (c : ℂ) (v : Vec) : eval (c • v) (H*Q) = c ^ (d+1) * eval v (H*Q) := by
    rw [← hQ,(form d).eval_coeff,(form d).eval_coeff,(form d).hom]
  obtain ⟨r,_,_,hh,_⟩ := Least.homogeneous_factors hn hom
  cases r with
  | zero => exact Least.unit_of_degree_zero (left_ne_zero_of_mul hn) hh
  | succ m =>
    obtain ⟨v,hv,hl,hz⟩ := Levi.LineZero.homogeneous_zero (fun v => eval v H)
      (fun v => (Levi.EntirePolynomial.eval_analyticAt H v).differentiableAt) hh
      (ContinuousLinearMap.proj 2)
    exfalso
    apply regular_infinity d hv hl
    funext j
    obtain ⟨R,hR⟩ := hdiv j
    rw [← (form d).eval_coeff,hR,map_mul,hz,zero_mul,Pi.zero_apply]

end Levi.CP2.Jouanolou
