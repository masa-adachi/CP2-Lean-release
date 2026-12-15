import Levi.Forms
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# The differential algebra of the two transgressions

Here `*` denotes the wedge product. The proofs are universal identities in
a supercommutative complex differential algebra with the Dolbeault operators.
No existence of charts, of a bundle metric, of an extension across a deleted
set or of a Stokes theorem is asserted here. In a holomorphic frame the
intended inputs are `f = 2L`, `h = exp f`, `b = β`, `c = conjugate β`.
The scalar `h` is a *function* in the algebra, not a constant scalar. In
particular the first derivatives of the length are retained in the calculation.
-/
namespace Levi.Transgression
open Complex

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Local exterior algebra interface. The parity automorphism `s` acts by the
sign of total degree. The only differential identities are the graded product
rules, the parity rules and the double-complex relations. -/
structure Calculus (R : Type*) [Ring R] [Algebra ℂ R] where
  s : R →ₐ[ℂ] R
  ss : ∀ a, s (s a) = a
  central : ∀ {a : R}, s a = a → ∀ b, a * b = b * a
  anticomm : ∀ {a b : R}, s a = -a → s b = -b → a * b = -(b * a)
  p : R →ₗ[ℂ] R
  q : R →ₗ[ℂ] R
  sp : ∀ a, s (p a) = -p (s a)
  sq : ∀ a, s (q a) = -q (s a)
  pp : ∀ a, p (p a) = 0
  qq : ∀ a, q (q a) = 0
  qp : ∀ a, q (p a) = -p (q a)
  p_mul : ∀ a b, p (a * b) = p a * b + s a * p b
  q_mul : ∀ a b, q (a * b) = q a * b + s a * q b

namespace Calculus
variable (D : Calculus R)

/-- Total differential. -/
def d : R →ₗ[ℂ] R := D.p + D.q

theorem d_mul (a b : R) : D.d (a * b) = D.d a * b + D.s a * D.d b := by
  simp only [d, LinearMap.add_apply, D.p_mul, D.q_mul, mul_add, add_mul]
  abel

theorem sd (a : R) : D.s (D.d a) = -D.d (D.s a) := by
  simp only [d, LinearMap.add_apply, map_add, D.sp, D.sq]
  abel

theorem dp (a : R) : D.d (D.p a) = -D.p (D.q a) := by
  simp only [d, LinearMap.add_apply, D.pp, D.qp, zero_add]

theorem dd (a : R) : D.d (D.d a) = 0 := by
  simp only [d, LinearMap.add_apply, map_add, D.pp, D.qq, D.qp]
  abel

theorem odd_sq {t : R} (ht : D.s t = -t) : t * t = 0 := by
  have he : (2 : ℂ) • (t * t) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (D.anticomm ht ht)
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- Repeated factors in a triple product, with arbitrary odd middle factor. -/
theorem repeat_odd {t a : R} (ht : D.s t = -t) (ha : D.s a = -a) :
    t * (a * t) = 0 := by
  rw [← mul_assoc, D.anticomm ht ha, neg_mul, mul_assoc, D.odd_sq ht, mul_zero, neg_zero]

/-- An ordinary connection difference, before scaling curvature by `-i`. -/
theorem raw_transgression {A B : R} (hA : D.s A = -A) :
    D.d ((A - B) * (D.d A + D.d B)) = D.d A ^ 2 - D.d B ^ 2 := by
  have ha : D.s (D.d A) = D.d A := by rw [D.sd, hA, map_neg, neg_neg]
  rw [D.d_mul, map_add, D.dd, D.dd, zero_add, mul_zero, add_zero,
    map_sub, sub_mul, mul_add, mul_add, D.central ha (D.d B)]
  simp only [pow_two]
  abel

/-- Curvature in the convention `P_A = -i dA`. -/
noncomputable def P (A : R) : R := (-I) • D.d A

theorem curvature_closed (A : R) : D.d (D.P A) = 0 := by
  rw [P, map_smul, D.dd, smul_zero]

theorem curvature_even {A : R} (hA : D.s A = -A) : D.s (D.P A) = D.P A := by
  rw [P, map_smul, D.sd, hA, map_neg, neg_neg]

/-- The Chern transgression three-form. -/
noncomputable def cs (A B : R) : R := (-I) • ((A - B) * (D.P A + D.P B))

theorem d_cs {A B : R} (hA : D.s A = -A) :
    D.d (D.cs A B) = D.P A ^ 2 - D.P B ^ 2 := by
  have h : (-I) • D.d (A - B) = D.P A - D.P B := by
    rw [map_sub, smul_sub]; rfl
  rw [cs, map_smul, D.d_mul, map_add, D.curvature_closed, D.curvature_closed,
    zero_add, mul_zero, add_zero, ← smul_mul_assoc, h, sub_mul, mul_add, mul_add,
    D.central (D.curvature_even hA) (D.P B)]
  simp only [pow_two]
  abel

/-- The two-step primitive, Part V, p. 10. -/
noncomputable def Xi (A η B ψ : R) : R :=
  D.cs A (A - η) + D.cs (A - η) B + (2 * I) • D.p ψ

theorem d_Xi {A η B ψ : R} (hA : D.s A = -A) (he : D.s η = -η) :
    D.d (D.Xi A η B ψ) =
      (D.P A ^ 2 - (2 * I) • D.p (D.q ψ)) - D.P B ^ 2 := by
  have hstar : D.s (A - η) = -(A - η) := by rw [map_sub, hA, he]; abel
  rw [Xi, map_add, map_add, D.d_cs hA, D.d_cs hstar, map_smul, D.dp, smul_neg]
  abel

/-- The unscaled rank-one form. -/
def ψ₀ (h b c : R) : R := h * (b * c)

/-- The rank-one form with the surface normalization. -/
noncomputable def Psi (h b c : R) : R := (I / 2) • ψ₀ h b c

/-- `D'β` in a holomorphic frame, where `f` is the logarithm of the squared length. -/
def cov (f b : R) : R := D.p b + D.p f * b

/-- The conjugate expression applied to the conjugate input. -/
def covBar (f c : R) : R := D.q c + D.q f * c

theorem q_psi {f h b c : R} (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b)
    (hqh : D.q h = D.q f * h) (hqb : D.q b = 0) :
    D.q (ψ₀ h b c) = -(h * b * D.covBar f c) := by
  have hqf : D.s (D.q f) = -D.q f := by rw [D.sq, hf]
  rw [ψ₀, D.q_mul, D.q_mul, hh, hb, hqh, hqb, zero_mul, zero_add, neg_mul,
    mul_neg, ← D.central hh (D.q f), mul_assoc, ← mul_assoc (D.q f) b c,
    D.anticomm hqf hb, neg_mul, mul_neg, covBar]
  simp only [mul_add, mul_assoc]
  abel

theorem p_covBar {f c : R} (hpc : D.p c = 0) :
    D.p (D.covBar f c) = D.p (D.q f) * c := by
  have he : D.p (D.q c) = 0 := by
    have := D.qp c
    rw [hpc, map_zero] at this
    exact neg_eq_zero.mp this.symm
  rw [covBar, map_add, D.p_mul, he, hpc, mul_zero, add_zero, zero_add]

/-- Product-rule computation before multiplying by `i/2`. In particular the
covariant-derivative product has the negative sign at this stage. -/
theorem pq_psi {f h b c : R} (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b)
    (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    D.p (D.q (ψ₀ h b c)) =
      D.p (D.q f) * ψ₀ h b c - h * (D.cov f b * D.covBar f c) := by
  have hp : D.p (h * b) = h * D.cov f b := by
    rw [D.p_mul, hph, hh, ← D.central hh (D.p f), mul_assoc, cov, mul_add, add_comm]
  have hk : D.s (D.p (D.q f)) = D.p (D.q f) := by
    rw [D.sp, D.sq, hf, map_neg, neg_neg]
  rw [D.q_psi hf hh hb hqh hqb, map_neg, D.p_mul, hp, map_mul, hh, hb,
    D.p_covBar hpc, mul_neg, neg_mul, ← mul_assoc (h * b) (D.p (D.q f)) c,
    ← D.central hk (h * b), ψ₀]
  simp only [mul_assoc]
  abel

theorem Psi_sq {h b c : R} (hh : D.s h = h) (hb : D.s b = -b) (hc : D.s c = -c) :
    Psi h b c * Psi h b c = 0 := by
  have hbc : b * c * (b * c) = 0 := by
    rw [← mul_assoc, mul_assoc b c b, D.repeat_odd hb hc, zero_mul]
  rw [Psi, smul_mul_assoc, mul_smul_comm, ψ₀, ← mul_assoc, mul_assoc h (b * c) h,
      ← D.central hh (b * c), ← mul_assoc h h (b * c), mul_assoc (h * h), hbc, mul_zero,
      smul_zero, smul_zero]

/-- The covariant derivative identity (12) of Part V, multiplied by two. -/
theorem twice_ddbar {f h b c : R} (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b)
    (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    (2 * I) • D.p (D.q (Psi h b c)) =
      (2 : ℂ) • (D.P (D.p f) * Psi h b c) + h * (D.cov f b * D.covBar f c) := by
  rw [Psi, map_smul, map_smul, D.pq_psi hf hh hb hph hqh hqb hpc, P, D.dp,
      smul_mul_assoc, mul_smul_comm, neg_mul, smul_smul, smul_smul, smul_smul]
  have hu : (2 * I) * (I / 2) = -1 := by
    calc
      _ = I * I := by ring
      _ = _ := Complex.I_mul_I
  have hv : (2 : ℂ) * -I * (I / 2) = 1 := by
    calc
      _ = -(I * I) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg]
  rw [hu, hv, neg_one_smul, one_smul]; abel

/-- Equation (13) as a four-form identity. The numerical sign uses the trace
condition and the Hermitian orientation, separate from this equality. -/
theorem four_form {f h b c : R} (hf : D.s f = f) (hh : D.s h = h)
    (hb : D.s b = -b) (hc : D.s c = -c)
    (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    D.P (D.p f) ^ 2 - (2 * I) • D.p (D.q (Psi h b c)) =
      (D.P (D.p f) - Psi h b c) ^ 2 - h * (D.cov f b * D.covBar f c) := by
  have hev : D.s (D.p f) = -D.p f := by rw [D.sp, hf]
  rw [D.twice_ddbar hf hh hb hph hqh hqb hpc, two_smul, pow_two, pow_two, sub_mul,
      mul_sub, mul_sub, D.Psi_sq hh hb hc, D.central (D.curvature_even hev) (Psi h b c)]
  abel

/-- The global transgression and the local four-form calculation combined. -/
theorem combined {f h b c η B : R} (hf : D.s f = f) (hh : D.s h = h)
    (hb : D.s b = -b) (hc : D.s c = -c) (he : D.s η = -η)
    (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    D.d (D.Xi (D.p f) η B (Psi h b c)) =
      (D.P (D.p f) - Psi h b c) ^ 2 - h * (D.cov f b * D.covBar f c) - D.P B ^ 2 := by
  have hev : D.s (D.p f) = -D.p f := by rw [D.sp, hf]
  rw [D.d_Xi hev he, D.four_form hf hh hb hc hph hqh hqb hpc]

/-- If a connection is a function times a closed transverse one-form, its
curvature has that transverse factor as well. -/
theorem P_vertical {v t : R} (ht : D.d t = 0) :
    D.P (v * t) = (-I) • (D.d v * t) := by
  rw [P, D.d_mul, ht, mul_zero, add_zero]

theorem P_vertical_sq {v t : R} (hv : D.s v = v) (hot : D.s t = -t)
    (ht : D.d t = 0) : D.P (v * t) ^ 2 = 0 := by
  have hod : D.s (D.d v) = -D.d v := by rw [D.sd, hv]
  rw [pow_two, D.P_vertical ht, smul_mul_assoc, mul_smul_comm,
    mul_assoc, D.repeat_odd hot hod, mul_zero, smul_zero, smul_zero]

theorem cs_vertical {u v t : R} (hu : D.s u = u) (hv : D.s v = v)
    (hot : D.s t = -t) (ht : D.d t = 0) :
    D.cs (u * t) (v * t) = 0 := by
  have hdu : D.s (D.d u) = -D.d u := by rw [D.sd, hu]
  have hdv : D.s (D.d v) = -D.d v := by rw [D.sd, hv]
  rw [cs, D.P_vertical ht, D.P_vertical ht, ← sub_mul, mul_assoc, mul_add,
    mul_smul_comm, D.repeat_odd hot hdu, smul_zero, zero_add, mul_smul_comm,
    D.repeat_odd hot hdv, smul_zero, mul_zero, smul_zero]

/-- `∂Ψ = η ∧ Ψ` on an adapted chart. -/
theorem p_Psi_adapted {f h t c u η : R} (hh : D.s h = h) (hot : D.s t = -t)
    (hph : D.p h = D.p f * h) (hpt : D.p t = 0) (hpc : D.p c = 0)
    (hstar : D.p f - η = u * t) :
    D.p (Psi h t c) = η * Psi h t c := by
  have hkill : (D.p f - η) * (h * (t * c)) = 0 := by
    rw [hstar, ← mul_assoc, ← D.central hh (u * t), mul_assoc, mul_assoc u t,
      ← mul_assoc t t, D.odd_sq hot, zero_mul, mul_zero, mul_zero]
  rw [sub_mul] at hkill
  rw [Psi, map_smul, ψ₀, D.p_mul, D.p_mul, hpt, hpc, zero_mul, mul_zero,
    zero_add, mul_zero, add_zero, hph, mul_assoc, sub_eq_zero.mp hkill, mul_smul_comm]

/-- The cancellation (15). The normal parts of `A - η` and `B` are arbitrary
functions times `t = dt_i`. No size estimate on these functions is required. -/
theorem Xi_adapted {f h t c u v η : R} (hh : D.s h = h) (hot : D.s t = -t)
    (hph : D.p h = D.p f * h) (hpt : D.p t = 0) (hqt : D.q t = 0)
    (hpc : D.p c = 0) (hu : D.s u = u) (hv : D.s v = v)
    (hstar : D.p f - η = u * t) :
    D.Xi (D.p f) η (v * t) (Psi h t c) =
      (-2 * I) • (η * (D.P (D.p f) - Psi h t c)) + η * D.d η := by
  have hdt : D.d t = 0 := by rw [d, LinearMap.add_apply, hpt, hqt, zero_add]
  have hmid : D.cs (D.p f - η) (v * t) = 0 := by
    rw [hstar, D.cs_vertical hu hv hot hdt]
  have hP : D.P (D.p f - η) = D.P (D.p f) + I • D.d η := by
    simp only [P, map_sub, smul_sub, neg_smul, sub_neg_eq_add]
  rw [Xi, hmid, add_zero, D.p_Psi_adapted hh hot hph hpt hpc hstar,
    cs, sub_sub_cancel, hP, mul_add, mul_add, mul_smul_comm, smul_add,
    smul_add, smul_smul, neg_mul I I, Complex.I_mul_I, neg_neg, one_smul, mul_sub]
  module

/-- Closure of the singular transverse summand. This is the algebraic part
of Part III-v2, p. 7. `a` is the singular coefficient, whose differential
is a combination of the two closed transverse differentials. -/
theorem closed_singular {a t c u v : R} (ht : D.s t = -t) (hc : D.s c = -c)
    (hdt : D.d t = 0) (hdc : D.d c = 0)
    (ha : D.d a = u * t + v * c) :
    D.d (a * (t * c)) = 0 := by
  rw [D.d_mul, D.d_mul, hdt, hdc, zero_mul, mul_zero, zero_add, mul_zero, add_zero,
    ha, add_mul, mul_assoc u, ← mul_assoc t t, D.odd_sq ht, zero_mul, mul_zero,
    mul_assoc v, D.repeat_odd hc ht, mul_zero, zero_add]

/-- The analogous `bar∂` closure needed for the second Stokes primitive. -/
theorem q_closed_singular {a t c v : R} (ht : D.s t = -t) (hc : D.s c = -c)
    (hqt : D.q t = 0) (hqc : D.q c = 0) (ha : D.q a = v * c) :
    D.q (a * (t * c)) = 0 := by
  rw [D.q_mul, D.q_mul, hqt, hqc, zero_mul, mul_zero, zero_add, mul_zero, add_zero,
    ha, mul_assoc, D.repeat_odd hc ht, mul_zero]

/-- Pole cancellation on the punctured collar, Part III-v2, p. 5.

This is a pointwise equality. `t, w, η, r, H` denote respectively dt, dy, η,
d(ya+b₁), dη.  The complex scalars on the left are the values of the singular
expressions at the point. The expression on the right is polynomial in `y`.
In particular only polynomial operations on the smooth data remain. -/
theorem collar_expansion {t w η r : R} (H : R) (a b₁ y : ℂ) (hy : y ≠ 0)
    (ht : D.s t = -t) (hw : D.s w = -w) (he : D.s η = -η) (hr : D.s r = -r) :
    ((I / y + y * a - b₁) • t + (y ^ 2) • η) *
      ((-I / y ^ 2) • (w * t) + r * t + (2 * y) • (w * η) + (y ^ 2) • H) =
      (2 * (I + y ^ 2 * a - y * b₁)) • (t * (w * η)) +
      (I * y + y ^ 3 * a - y ^ 2 * b₁) • (t * H) +
      (-I) • (η * (w * t)) +
      y ^ 2 • (η * (r * t)) + y ^ 4 • (η * H) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    D.repeat_odd ht hw, D.repeat_odd ht hr, D.repeat_odd he hw,
    smul_zero, add_zero, zero_add]
  match_scalars <;> field_simp <;> ring

section Gauge

/-! ### Rank-one change of frame
Here `u` is the nonvanishing transition function and `v` its inverse. -/

theorem d_one : D.d 1 = 0 := by
  have h := D.d_mul (1 : R) 1
  rw [one_mul, mul_one, map_one D.s, one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero (D.d 1)).symm))

theorem d_inverse {u v : R} (hu : D.s u = u) (huv : u * v = 1) :
    D.d v = -(v * (D.d u * v)) := by
  have hvu : v * u = 1 := by rw [← D.central hu, huv]
  have h := congrArg (fun x => v * x) (D.d_mul u v)
  dsimp only at h
  rw [huv, D.d_one, mul_zero, hu, mul_add, ← mul_assoc v u, hvu, one_mul] at h
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h.symm)

theorem closed_log {u v : R} (hu : D.s u = u) (hv : D.s v = v)
    (huv : u * v = 1) : D.d (v * D.d u) = 0 := by
  have hod : D.s (D.d u) = -D.d u := by rw [D.sd, hu]
  rw [D.d_mul, D.dd, mul_zero, add_zero, D.d_inverse hu huv, neg_mul,
    ← D.central hv (D.d u), mul_assoc, mul_assoc, D.odd_sq hod, mul_zero,
    mul_zero, neg_zero]

theorem change_P {u v : R} (A : R) (hu : D.s u = u) (hv : D.s v = v)
    (huv : u * v = 1) : D.P (A + v * D.d u) = D.P A := by
  rw [P, map_add, D.closed_log hu hv huv, add_zero]; rfl

theorem change_cs {u v : R} (A B : R) (hu : D.s u = u) (hv : D.s v = v)
    (huv : u * v = 1) :
    D.cs (A + v * D.d u) (B + v * D.d u) = D.cs A B := by
  rw [cs, add_sub_add_right_eq_sub, D.change_P A hu hv huv, D.change_P B hu hv huv]
  rfl

theorem change_Xi {u v : R} (A η B ψ : R) (hu : D.s u = u) (hv : D.s v = v)
    (huv : u * v = 1) :
    D.Xi (A + v * D.d u) η (B + v * D.d u) ψ = D.Xi A η B ψ := by
  have h : A + v * D.d u - η = A - η + v * D.d u := by abel
  rw [Xi, h, D.change_cs _ _ hu hv huv, D.change_cs _ _ hu hv huv]; rfl

theorem change_cov {u v f g : R} (b : R) (hu : D.s u = u) (hv : D.s v = v)
    (huv : u * v = 1) (hqv : D.q v = 0) (hg : D.p g = D.p f + v * D.d u) :
    D.cov g (v * b) = v * D.cov f b := by
  have hpv : D.p v = -(v * (D.d u * v)) := by
    rw [← D.d_inverse hu huv, d, LinearMap.add_apply, hqv, add_zero]
  rw [cov, cov, D.p_mul, hv, hpv, hg, add_mul, neg_mul, mul_add,
      ← mul_assoc (D.p f) v b, ← D.central hv (D.p f), mul_assoc v (D.p f)]
  simp only [mul_assoc]
  abel

/-- `U,V` stand for the conjugates of `u,v`, respectively. -/
theorem change_Psi {u v U V : R} (h b c : R) (hv : D.s v = v)
    (hV : D.s V = V) (huv : u * v = 1) (hUV : U * V = 1) :
    Psi (h * (u * U)) (v * b) (V * c) = Psi h b c := by
  have h1 : (v * b) * (V * c) = v * (V * (b * c)) := by
    rw [mul_assoc, ← mul_assoc b V c, ← D.central hV b, mul_assoc]
  have h2 : u * U * v = U := by
    rw [mul_assoc, ← D.central hv U, ← mul_assoc, huv, one_mul]
  rw [Psi, Psi, ψ₀, ψ₀, h1, mul_assoc h, ← mul_assoc (u * U) v, h2,
    ← mul_assoc U V, hUV, one_mul]

end Gauge

/-! ### Orientation of a unitary two-dimensional coframe -/

noncomputable def dz (x y : R) : R := x + I • y
noncomputable def dzBar (x y : R) : R := x - I • y

theorem dz_odd {x y : R} (hx : D.s x = -x) (hy : D.s y = -y) :
    D.s (dz x y) = -dz x y := by
  rw [dz, map_add, map_smul, hx, hy, smul_neg]; abel

theorem dzBar_odd {x y : R} (hx : D.s x = -x) (hy : D.s y = -y) :
    D.s (dzBar x y) = -dzBar x y := by
  rw [dzBar, map_sub, map_smul, hx, hy, smul_neg]; abel

theorem complex_area {x y : R} (hx : D.s x = -x) (hy : D.s y = -y) :
    dz x y * dzBar x y = (-2 * I) • (x * y) := by
  rw [dz, dzBar, add_mul, mul_sub, mul_sub, D.odd_sq hx, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm I y, D.odd_sq hy, smul_zero, smul_zero,
    sub_zero, D.anticomm hy hx, mul_smul_comm, smul_neg]
  module

/-- `dz₁ ∧ dz₂ ∧ dbar z₁ ∧ dbar z₂ = 4 dV`. The orientation sign uses
the swap of the two middle one-forms. -/
theorem complex_volume {x y u v : R} (hx : D.s x = -x) (hy : D.s y = -y)
    (hu : D.s u = -u) (hv : D.s v = -v) :
    (dz x y * dz u v) * (dzBar x y * dzBar u v) =
      (4 : ℂ) • ((x * y) * (u * v)) := by
  rw [mul_assoc, ← mul_assoc (dz u v), D.anticomm (D.dz_odd hu hv) (D.dzBar_odd hx hy),
    neg_mul, mul_neg, mul_assoc (dzBar x y), ← mul_assoc, D.complex_area hx hy,
    D.complex_area hu hv, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (-2 * I) * (-2 * I) = -4 := by
    calc
      _ = 4 * (I * I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [h, neg_smul, neg_neg]

open Levi.Forms

/-- A choice of real coframe. Independence is not needed for exterior product
identities. In applications `vol` is nonzero and positively oriented. -/
structure Coframe (D : Calculus R) where
  x : R
  y : R
  u : R
  v : R
  hx : D.s x = -x
  hy : D.s y = -y
  hu : D.s u = -u
  hv : D.s v = -v

theorem swap_middle {b c : R} (hb : D.s b = -b) (hc : D.s c = -c) (a d : R) :
    (a * b) * (c * d) = -((a * c) * (b * d)) := by
  rw [mul_assoc, ← mul_assoc b, D.anticomm hb hc, neg_mul, mul_neg, mul_assoc c, ← mul_assoc]

noncomputable def coeff (z w t r : R) (a b c d : ℂ) : R :=
  a • (z * t) + b • (z * r) + c • (w * t) + d • (w * r)

theorem coeff_mul {z w t r : R} (hz : D.s z = -z) (hw : D.s w = -w)
    (ht : D.s t = -t) (hr : D.s r = -r) (a b c d e f g k : ℂ) :
    coeff z w t r a b c d * coeff z w t r e f g k =
      (b * g + c * f - a * k - d * e) • ((z * w) * (t * r)) := by
  simp only [coeff, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    D.swap_middle ht hz, D.swap_middle hr hz, D.swap_middle ht hw, D.swap_middle hr hw,
    D.odd_sq hz, D.odd_sq hw, D.odd_sq ht, D.odd_sq hr,
    D.anticomm hw hz, D.anticomm hr ht, mul_zero, zero_mul, neg_zero, smul_zero, add_zero,
    zero_add, neg_mul, mul_neg, neg_neg, smul_neg]
  module

namespace Coframe

variable {D : Calculus R} (F : Coframe D)

def vol : R := (F.x * F.y) * (F.u * F.v)
noncomputable def z := dz F.x F.y
noncomputable def w := dz F.u F.v
noncomputable def t := dzBar F.x F.y
noncomputable def r := dzBar F.u F.v

theorem volume : (F.z * F.w) * (F.t * F.r) = (4 : ℂ) • F.vol :=
  D.complex_volume F.hx F.hy F.hu F.hv

noncomputable def form (H : Herm) : R :=
  (I / 2) • coeff F.z F.w F.t F.r H.a (H.x + H.y * I) (H.x - H.y * I) H.b

/-- The scalar definition of `Herm.wedge` is the actual coefficient of a
wedge product in a unitary coframe. -/
theorem wedge (H K : Herm) :
    F.form H * F.form K = (H.wedge K : ℂ) • F.vol := by
  have hz : D.s F.z = -F.z := D.dz_odd F.hx F.hy
  have hw : D.s F.w = -F.w := D.dz_odd F.hu F.hv
  have ht : D.s F.t = -F.t := D.dzBar_odd F.hx F.hy
  have hr : D.s F.r = -F.r := D.dzBar_odd F.hu F.hv
  rw [form, form, smul_mul_assoc, mul_smul_comm, D.coeff_mul hz hw ht hr, F.volume,
    smul_smul, smul_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp [Herm.wedge, Complex.div_re, Complex.div_im] <;> ring

theorem form_diff (H K : Herm) : F.form H - F.form K = F.form (H.diff K) := by
  simp only [form, coeff, Herm.diff, Complex.ofReal_sub]
  module

noncomputable def beta (b : Covector) : R :=
  (b.u + b.v * I) • F.z + (b.w + b.z * I) • F.w

noncomputable def betaBar (b : Covector) : R :=
  (b.u - b.v * I) • F.t + (b.w - b.z * I) • F.r

/-- Multiplicativity in the two coefficient functions recovers the rank-one
matrix from the real and imaginary parts of the covector. -/
theorem rank_one (b : Covector) (l : ℝ) :
    (I / 2) • ((l : ℂ) • (F.beta b * F.betaBar b)) = F.form (b.psi l) := by
  unfold form
  congr 1
  simp only [beta, betaBar, coeff, Covector.psi, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  match_scalars <;> apply Complex.ext <;> simp [pow_two] <;> ring_nf <;> simp

noncomputable def deriv (j : Jet) : R := (j.u + j.v * I) • (F.z * F.w)
noncomputable def derivBar (j : Jet) : R := (j.u - j.v * I) • (F.t * F.r)

theorem torsion (j : Jet) :
    ((j.l ^ 2 : ℝ) : ℂ) • (F.deriv j * F.derivBar j) = (j.torsion : ℂ) • F.vol := by
  rw [deriv, derivBar, smul_mul_assoc, mul_smul_comm, F.volume, smul_smul,
    smul_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp [Jet.torsion, pow_two] <;> ring

end Coframe

section Evaluation
variable {W : Type*} [Ring W] [Algebra ℂ W] {G : Calculus W}

/-- Pointwise frame data. `ev` is evaluation of forms at a point. No
compatibility of evaluation with differentiation is assumed. Only the six
raw tensor coefficients are inputs. The four-form density is a consequence. -/
structure AtPoint (F : Coframe G) (ev : R →ₐ[ℂ] W) (j : Jet)
    (f h b c : R) : Prop where
  length : ev h = algebraMap ℂ W ((j.l ^ 2 : ℝ) : ℂ)
  curvature : ev (D.P (D.p f)) = F.form j.P
  one : ev b = F.beta j.β
  conjugate : ev c = F.betaBar j.β
  covariant : ev (D.cov f b) = F.deriv j
  covariantBar : ev (D.covBar f c) = F.derivBar j

variable {D} {F : Coframe G} {ev : R →ₐ[ℂ] W} {j : Jet} {f h b c : R}

theorem AtPoint.psi (E : D.AtPoint F ev j f h b c) :
    ev (Psi h b c) = F.form j.psi := by
  rw [Psi, ψ₀, map_smul, map_mul, map_mul, E.length, E.one, E.conjugate,
    ← Algebra.smul_def, F.rank_one]; rfl

theorem AtPoint.density (E : D.AtPoint F ev j f h b c) {η B : R}
    (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b) (hc : D.s c = -c)
    (he : D.s η = -η) (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    ev (D.d (D.Xi (D.p f) η B (Psi h b c)) + D.P B ^ 2) =
      (j.density : ℂ) • F.vol := by
  rw [D.combined hf hh hb hc he hph hqh hqb hpc, sub_add_cancel, map_sub, map_pow,
    map_sub, E.curvature, E.psi, F.form_diff, pow_two, F.wedge, map_mul, map_mul,
    E.length, E.covariant, E.covariantBar, ← Algebra.smul_def, F.torsion, j.subtract_square,
    Complex.ofReal_sub, sub_smul]
  rfl

/-- The sign of the full density, with the four-form identity proved first. -/
theorem AtPoint.nonpositive (E : D.AtPoint F ev j f h b c) {η B : R}
    (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b) (hc : D.s c = -c)
    (he : D.s η = -η) (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) (heq : j.residual = 0) :
    ∃ r : ℝ, r ≤ 0 ∧
      ev (D.d (D.Xi (D.p f) η B (Psi h b c)) + D.P B ^ 2) = (r : ℂ) • F.vol :=
  ⟨j.density, j.sign heq, E.density hf hh hb hc he hph hqh hqb hpc⟩

/-- The separate curvature square used in the smooth case. -/
theorem AtPoint.square (E : D.AtPoint F ev j f h b c) :
    ev (D.P (D.p f) ^ 2) = (j.P.wedge j.P : ℂ) • F.vol := by
  rw [map_pow, E.curvature, pow_two, F.wedge]

/-- The primitive for the second smooth Stokes calculation gives exactly
the scalar coefficient `Jet.ddPsi`, including the factor one half. -/
theorem AtPoint.second_stokes (E : D.AtPoint F ev j f h b c)
    (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b)
    (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0) :
    ev (D.d (I • D.q (Psi h b c))) = (j.ddPsi : ℂ) • F.vol := by
  have hv : D.d (D.q (Psi h b c)) = D.p (D.q (Psi h b c)) := by
    rw [d, LinearMap.add_apply, D.qq, add_zero]
  apply smul_right_injective W (show (2 : ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [map_smul, hv, ← map_smul ev, smul_smul, D.twice_ddbar hf hh hb hph hqh hqb hpc,
    map_add, map_smul, map_mul, E.curvature, E.psi, F.wedge, map_mul, map_mul, E.length,
    E.covariant, E.covariantBar, ← Algebra.smul_def, F.torsion]
  simp only [Jet.ddPsi, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
  module

/-- The local identity for compactly supported Stokes in the rough case.
`rep` reads off the complex coefficient of the positive volume form.
In particular the flux occurs with a **plus** sign on the right, after the
integral of the final exact four-form is dropped. Here the identity still
retains this last term, before integration. -/
theorem AtPoint.cutoff (E : D.AtPoint F ev j f h b c) {η B χ : R}
    (hf : D.s f = f) (hh : D.s h = h) (hb : D.s b = -b) (hc : D.s c = -c)
    (he : D.s η = -η) (hph : D.p h = D.p f * h) (hqh : D.q h = D.q f * h)
    (hqb : D.q b = 0) (hpc : D.p c = 0)
    (rep : W →ₗ[ℂ] ℂ) (hn : rep F.vol = 1)
    (r : ℝ) (hχ : D.s χ = χ) (hr : ev χ = algebraMap ℂ W (r : ℂ)) :
    r * (rep (ev (D.P B ^ 2))).re =
      r * j.density + (rep (ev (D.d χ * D.Xi (D.p f) η B (Psi h b c)))).re -
        (rep (ev (D.d (χ * D.Xi (D.p f) η B (Psi h b c))))).re := by
  have hX := E.density (B := B) hf hh hb hc he hph hqh hqb hpc
  rw [map_add] at hX
  rw [D.d_mul, hχ, map_add, map_mul ev χ, hr, ← Algebra.smul_def,
    eq_sub_of_add_eq hX, map_add, map_smul, map_sub, map_smul, hn, smul_eq_mul, smul_eq_mul,
    mul_one]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

end Evaluation

end Calculus
end Levi.Transgression
