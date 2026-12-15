import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Comparison and cutoff estimates for the correcting equation

Part III (revision 2), pp. 8–9, and Part VI, p. 13.

A positive maximum gives the weak Laplacian comparison at that point. We
take this pointwise differential property as input on admissible functions.
In a collar the operator may be the rescaled operator r² Δ. Its positive
zeroth order coefficient is then r² E. The barrier estimate is proved by
comparison with the *nonlinear* equation, avoiding a limiting argument for
a divided difference.

For the cutoff we use ε = t⁴. Then ε^(7/4) = t⁷ and the gradient scale is
t³. The final estimate uses an actual integral for any finite measure.
No Dirichlet existence theorem, collar construction, or gradient estimate is
asserted here.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace Levi.Barrier

section Boundary

/-- In an adapted frame, d is the squared norm of dt. -/
theorem potential_formula {y : ℝ} (hy : y ≠ 0) (b d : ℝ) :
    d * Real.exp (2 * (-Real.log |y| + y ^ 2 * b)) =
      d * Real.exp (2 * y ^ 2 * b) / y ^ 2 := by
  rw [show 2 * (-Real.log |y| + y ^ 2 * b) =
      -(Real.log |y| + Real.log |y|) + 2 * y ^ 2 * b by ring,
      Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_log (abs_pos.mpr hy),
      ← sq, sq_abs]
  ring

/-- The constant term 2bd of the transverse potential cancels that of
the Laplacian. Here g denotes ⟨∇y,∇b⟩, h denotes Δb. We assume the
Laplacian product rule already expanded using Δy = 0 and |∇y|² = d. -/
theorem boundary_error {y b d g h Q E : ℝ}
    (hy : y ≠ 0) (hy' : |y| ≤ 1) (hb : |2 * y ^ 2 * b| ≤ 1)
    (hQ : Q = d / y ^ 2 + 2 * b * d + 4 * y * g + y ^ 2 * h)
    (hE : E = d * Real.exp (2 * (-Real.log |y| + y ^ 2 * b))) :
    |Q - E| ≤ (4 * |g| + |h| + 4 * |d| * b ^ 2) * |y| := by
  rw [potential_formula hy] at hE
  have hrem : |E - (d / y ^ 2 + 2 * b * d)| ≤ 4 * |d| * b ^ 2 * y ^ 2 := by
    rw [show E - (d / y ^ 2 + 2 * b * d) =
          d * (Real.exp (2 * y ^ 2 * b) - 1 - 2 * y ^ 2 * b) / y ^ 2 by
        rw [hE]; field_simp; ring,
        abs_div, abs_mul, abs_of_nonneg (sq_nonneg y)]
    apply (div_le_iff₀ (sq_pos_of_ne_zero hy)).mpr
    refine (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hb)
      (abs_nonneg d)).trans ?_
    exact le_of_eq (by ring)
  have hysq : y ^ 2 ≤ |y| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg y) hy'
  rw [show Q - E = (4 * y * g + y ^ 2 * h) - (E - (d / y ^ 2 + 2 * b * d)) by
      rw [hQ]; ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) hrem).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y),
      abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hysq (abs_nonneg h),
    mul_le_mul_of_nonneg_left hysq (show 0 ≤ 4 * |d| * b ^ 2 by positivity)]

/-- A quantitative substitute for the limit r² E₀ → 1, sufficient for
the nonlinear comparison. The first-order metric expansion is input. -/
theorem scaled_potential_lower {r y b d E : ℝ}
    (hy : y ≠ 0) (hb : |2 * y ^ 2 * b| ≤ 1 / 16)
    (hm : |r ^ 2 * d / y ^ 2 - 1| ≤ 1 / 16)
    (hE : E = d * Real.exp (2 * (-Real.log |y| + y ^ 2 * b))) :
    7 / 8 ≤ r ^ 2 * E := by
  rw [hE, potential_formula hy, show r ^ 2 * (d * Real.exp (2 * y ^ 2 * b) / y ^ 2)
      = (r ^ 2 * d / y ^ 2) * Real.exp (2 * y ^ 2 * b) by ring]
  have h1 : 15 / 16 ≤ r ^ 2 * d / y ^ 2 := by linarith [(abs_le.mp hm).1]
  have h2 : 15 / 16 ≤ Real.exp (2 * y ^ 2 * b) := by
    linarith [(abs_le.mp hb).1, Real.add_one_le_exp (2 * y ^ 2 * b)]
  exact le_trans (show (7:ℝ) / 8 ≤ (15/16) * (15/16) by norm_num)
    (mul_le_mul h1 h2 (by norm_num) (by linarith))

end Boundary

/-- Evaluation of the one-dimensional radial derivatives in the formula
r² Δ(P ∘ r) = r² (P″ + (Δr) P′), with |∇r| = 1.
Here d is Δr, not the scaled variable used in `radial_signs`. -/
theorem radial_derivatives {r p : ℝ} (hr : 0 < r) (hp : 1 ≤ p) (d C : ℝ) :
    let P : ℝ → ℝ := fun x => x ^ p
    r ^ 2 * C * (deriv (deriv P) r + d * deriv P r) =
      (p * (p - 1) + p * (r * d)) * (C * r ^ p) := by
  dsimp only
  rw [Real.deriv_rpow_const' hp]
  have h := (Real.hasDerivAt_rpow_const (x := r) (p := p - 1)
    (Or.inl hr.ne')).const_mul p
  rw [h.deriv]
  dsimp only
  rw [Real.rpow_sub_one hr.ne' (p - 1), Real.rpow_sub_one hr.ne' p]
  field_simp
  ring

section Comparison

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A closed cut domain X with boundary distinguished by a set. The domain
of D can encode the differentiability class needed at a maximum. -/
structure Operator (X : Type*) [TopologicalSpace X] where
  bd : Set X
  adm : Set (X → ℝ)
  D : (X → ℝ) → X → ℝ
  cont : ∀ u ∈ adm, Continuous u
  contact : ∀ u ∈ adm, ∀ v ∈ adm, ∀ x ∉ bd,
    IsMaxOn (fun y => u y - v y) univ x → D u x ≤ D v x

/-- The signed equation for v is F(v) = 0. -/
def Operator.F (A : Operator X) (E f v : X → ℝ) (x : X) : ℝ :=
  A.D v x + f x - E x * (Real.exp (2 * v x) - 1)

/-- Comparison from compactness and pointwise contact. A strict inequality
in the equation permits E to vanish on part of the interior. -/
theorem compare (A : Operator X) {u v E f : X → ℝ}
    (hu : u ∈ A.adm) (hv : v ∈ A.adm)
    (hbd : ∀ x ∈ A.bd, u x ≤ v x) (hE : ∀ x ∉ A.bd, 0 ≤ E x)
    (hF : ∀ x ∉ A.bd, A.F E f v x < A.F E f u x) :
    ∀ x, u x ≤ v x := by
  intro x
  by_contra! h
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set X).Nonempty from ⟨x, mem_univ x⟩)
    ((A.cont u hu).sub (A.cont v hv)).continuousOn
  have hxy : u x - v x ≤ u y - v y := hy (mem_univ x)
  have hpos : v y < u y := by linarith
  have hi : y ∉ A.bd := fun hby => not_lt_of_ge (hbd y hby) hpos
  have hd := A.contact u hu v hv y hi hy
  have he := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (show 2 * v y ≤ 2 * u y by linarith)) 1)
    (hE y hi)
  have hFy := hF y hi
  unfold Operator.F at hFy
  linarith

/-- A symmetric pair of strict barriers controls every admissible solution. -/
theorem squeeze_solution (A : Operator X) {v B E f : X → ℝ}
    (hv : v ∈ A.adm) (hb : B ∈ A.adm) (hn : (-B) ∈ A.adm)
    (hbd : ∀ x ∈ A.bd, |v x| ≤ B x) (hE : ∀ x ∉ A.bd, 0 ≤ E x)
    (hsol : ∀ x ∉ A.bd, A.F E f v x = 0)
    (hp : ∀ x ∉ A.bd, A.F E f B x < 0)
    (hm : ∀ x ∉ A.bd, 0 < A.F E f (-B) x) :
    ∀ x, |v x| ≤ B x := by
  intro x
  apply abs_le.mpr
  constructor
  · exact compare A hn hv (fun y h => (abs_le.mp (hbd y h)).1) hE
      (fun y h => (hsol y h).trans_lt (hm y h)) x
  · exact compare A hv hb (fun y h => (abs_le.mp (hbd y h)).2) hE
      (fun y h => (hp y h).trans_eq (hsol y h).symm) x

/-- Global Poisson barrier Dψ = -C. This gives first-order control if a
linear bound on ψ is available from boundary regularity. -/
theorem poisson_bound (A : Operator X) {v ψ E f : X → ℝ} {C : ℝ}
    (hv : v ∈ A.adm) (hb : ψ ∈ A.adm) (hn : (-ψ) ∈ A.adm)
    (hzero : ∀ x ∈ A.bd, v x = 0) (hψ : ∀ x, 0 ≤ ψ x)
    (hE : ∀ x ∉ A.bd, 0 ≤ E x) (hf : ∀ x ∉ A.bd, |f x| < C)
    (hsol : ∀ x ∉ A.bd, A.F E f v x = 0)
    (hD : ∀ x ∉ A.bd, A.D ψ x = -C ∧ A.D (-ψ) x = C) :
    ∀ x, |v x| ≤ ψ x := by
  refine squeeze_solution A hv hb hn
    (fun x h => by rw [hzero x h, abs_zero]; exact hψ x) hE hsol ?_ ?_
  · intro x h
    have he := mul_nonneg (hE x h) (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (show 0 ≤ 2 * ψ x by linarith [hψ x])))
    unfold Operator.F
    linarith [(hD x h).1, (abs_lt.mp (hf x h)).2]
  · intro x h
    have he := mul_nonpos_of_nonneg_of_nonpos (hE x h) (sub_nonpos.mpr
      (Real.exp_le_one_iff.mpr (show 2 * (-ψ) x ≤ 0 by
        simp only [Pi.neg_apply]; linarith [hψ x])))
    unfold Operator.F
    linarith [(hD x h).2, (abs_lt.mp (hf x h)).1]

/-- Elementary lower bound on the exponential response at -b. -/
theorem exp_drop {b : ℝ} (h : 0 ≤ b) (hs : b ≤ 1 / 16) :
    7 / 4 * b ≤ 1 - Real.exp (2 * (-b)) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * b))
    (Real.exp_pos (2 * (-b))).le
  rw [← Real.exp_add, show 2 * b + 2 * (-b) = 0 by ring, Real.exp_zero] at he
  have hl := Real.add_one_le_exp (2 * (-b))
  nlinarith [mul_le_mul_of_nonneg_left hl h]

/-- The fixed constants implement the slack 21/16 < 2 in the power
barrier. Here b = C r^(7/4), d = r Δr, E = r² E₀ and f = r² f₀. -/
theorem radial_signs {b d E f : ℝ} (h : 0 < b) (hs : b ≤ 1 / 16)
    (hd : d ≤ 1 / 16) (he : 7 / 8 ≤ E) (hf : |f| ≤ b / 16) :
    let L := (7 / 4 * (7 / 4 - 1) + 7 / 4 * d) * b
    L + f - E * (Real.exp (2 * b) - 1) < 0 ∧
      0 < -L + f - E * (Real.exp (2 * (-b)) - 1) := by
  have hL := mul_le_mul_of_nonneg_right hd h.le
  have hlo : 0 ≤ E := by linarith
  have hplus := mul_le_mul
    (show (7:ℝ) / 8 ≤ E from he)
    (show 2 * b ≤ Real.exp (2 * b) - 1 by linarith [Real.add_one_le_exp (2 * b)])
    (by positivity) hlo
  have hminus := mul_le_mul he (exp_drop h.le hs) (by positivity) hlo
  dsimp
  constructor <;> linarith [(abs_le.mp hf).1, (abs_le.mp hf).2]

/-- The radial chain rule for r²Δ applied to both signs of B is an input,
as are the outer boundary comparison and collar size. The conclusion is
the improved interior decay. -/
theorem radial_bound (A : Operator X) {v B d E f : X → ℝ}
    (hv : v ∈ A.adm) (hb : B ∈ A.adm) (hn : (-B) ∈ A.adm)
    (hbd : ∀ x ∈ A.bd, |v x| ≤ B x)
    (hB : ∀ x ∉ A.bd, 0 < B x ∧ B x ≤ 1 / 16)
    (hd : ∀ x ∉ A.bd, d x ≤ 1 / 16) (hE : ∀ x ∉ A.bd, 7 / 8 ≤ E x)
    (hf : ∀ x ∉ A.bd, |f x| ≤ B x / 16)
    (hsol : ∀ x ∉ A.bd, A.F E f v x = 0)
    (hD : ∀ x ∉ A.bd,
      A.D B x = (7 / 4 * (7 / 4 - 1) + 7 / 4 * d x) * B x ∧
      A.D (-B) x = -A.D B x) :
    ∀ x, |v x| ≤ B x := by
  have signs := fun x h => radial_signs (hB x h).1 (hB x h).2 (hd x h) (hE x h) (hf x h)
  refine squeeze_solution A hv hb hn hbd (fun x h => by linarith [hE x h]) hsol ?_ ?_
  · intro x h
    unfold Operator.F
    rw [(hD x h).1]
    exact (signs x h).1
  · intro x h
    unfold Operator.F
    rw [(hD x h).2, (hD x h).1, Pi.neg_apply]
    exact (signs x h).2

end Comparison

section Transition

/-- Lipschitz bound on the exponential in the thin strip. -/
theorem exp_small {v : ℝ} (hv : |v| ≤ 1 / 4) :
    |Real.exp (2 * v) - 1| ≤ 4 * |v| := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * v)))
    (Real.exp_pos (2 * v)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  have htop : Real.exp (2 * v) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hv).2 (Real.exp_pos (2 * v)).le]
  apply abs_le.mpr
  constructor
  · linarith [Real.add_one_le_exp (2 * v), neg_le_abs v, abs_nonneg v]
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self v) (Real.exp_pos (2 * v)).le,
      mul_le_mul_of_nonneg_left htop (abs_nonneg v)]

/-- Cancellation of the scale t^m. The cases m = 3 and 7 concern the
cross term and the potential or second derivative, respectively. -/
theorem scaled_mul {t K L a b : ℝ} {m : ℕ} (ht : 0 < t)
    (ha : t ^ (m+1) * |a| ≤ K) (hb : |b| ≤ L * t ^ m) :
    t * |a * b| ≤ K * L := by
  rw [abs_mul]
  apply le_of_mul_le_mul_right _ (show 0 < t ^ m by positivity)
  calc
    _ = (t ^ (m+1) * |a|) * |b| := by ring
    _ ≤ K * (L * t ^ m) :=
      mul_le_mul ha hb (abs_nonneg b) (le_trans (by positivity) ha)
    _ = _ := by ring

/-- Pointwise data before the cutoff residual is estimated.
`cross` denotes ⟨∇χ,∇v⟩, `gv` and `gc` bound the norms of these
gradients. The two Laplacian formulas are exactly the equation and the
product rule. -/
structure Transition (t K R : ℝ) where
  v : ℝ
  χ : ℝ
  E : ℝ
  f : ℝ
  gv : ℝ
  gc : ℝ
  cross : ℝ
  dv : ℝ
  dc : ℝ
  hχ : |χ| ≤ 1
  hv : |v| ≤ K * t ^ 7
  small : |v| ≤ 1 / 4
  hgv : |gv| ≤ K * t ^ 3
  hgc : t ^ 4 * |gc| ≤ K
  hcross : |cross| ≤ |gc * gv|
  hdc : t ^ 8 * |dc| ≤ K
  hE : t ^ 8 * |E| ≤ K
  hf : t * |f| ≤ K
  eq : dv = E * (Real.exp (2 * v) - 1) - f
  residual : R = f + χ * dv + 2 * cross + dc * v -
      E * (Real.exp (2 * (χ * v)) - 1)

variable {t K R : ℝ}

/-- Estimate both exponential terms at the same scale. -/
theorem scaled_exp (ht : 0 < t) {E v : ℝ} (hE : t ^ 8 * |E| ≤ K)
    (hv : |v| ≤ K * t ^ 7) (hs : |v| ≤ 1 / 4) :
    t * |E * (Real.exp (2 * v) - 1)| ≤ 4 * K ^ 2 := by
  have h : |Real.exp (2 * v) - 1| ≤ (4 * K) * t ^ 7 :=
    (exp_small hs).trans (by linarith)
  convert scaled_mul (m := 7) ht hE h using 1
  ring

/-- The transition residual is at most (2K + 11K²)/t. -/
theorem transition_bound (ht : 0 < t) (s : Transition t K R) :
    t * |R| ≤ 2 * K + 11 * K ^ 2 := by
  have hχv : |s.χ * s.v| ≤ |s.v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) s.hχ
  have hA := scaled_exp ht s.hE s.hv s.small
  have hB := scaled_exp ht s.hE (hχv.trans s.hv) (hχv.trans s.small)
  have hD : t * |s.dv| ≤ 4 * K ^ 2 + K := by
    rw [s.eq]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans ?_
    rw [mul_add]
    exact add_le_add hA s.hf
  have hχD : t * |s.χ * s.dv| ≤ 4 * K ^ 2 + K := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg s.dv) s.hχ) ht.le).trans hD
  have hx := (mul_le_mul_of_nonneg_left s.hcross ht.le).trans
    (scaled_mul (m := 3) ht s.hgc s.hgv)
  have hdc := scaled_mul (m := 7) ht s.hdc s.hv
  rw [s.residual]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans
  rw [mul_add]
  have hadd (x y : ℝ) : t * |x + y| ≤ t * |x| + t * |y| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le
  have h1 := hadd s.f (s.χ * s.dv)
  have h2 := hadd (s.f + s.χ * s.dv) (2 * s.cross)
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h2
  have h3 := hadd (s.f + s.χ * s.dv + 2 * s.cross) (s.dc * s.v)
  linarith [s.hf]

/-- On a ball about a transition point, r ≤ 4ε. A coarse factor 128
keeps all constants rational while retaining the exact decay exponent. -/
theorem on_ball_power {r C v : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hs : r ≤ 4 * t ^ 4) (hv : |v| ≤ C * r ^ ((7:ℝ)/4)) :
    |v| ≤ (128 * C) * t ^ 7 := by
  have hl : r ≤ (2 * t) ^ 4 := hs.trans (by nlinarith [show 0 ≤ t ^ 4 by positivity])
  have hpow := Real.rpow_le_rpow hr hl (show 0 ≤ (7:ℝ) / 4 by norm_num)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left hpow hC).trans
  rw [← Real.rpow_natCast_mul (show 0 ≤ 2 * t by positivity),
    show ((4 : ℕ) : ℝ) * (7 / 4) = ((7 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- From the radial comparison and an interior estimate on one ball to
the two bounds for v and ∇v used in `Transition`. Here the parameter
space Y is the ball itself, x its center and gv the gradient norm there.
The hypothesis hgrad is the uninstantiated interior gradient estimate. -/
theorem rescale_gradient {Y : Type*} (x : Y) {v r E f dv : Y → ℝ}
    {C L gv : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hr : ∀ y, 0 ≤ r y ∧ r y ≤ 4 * t ^ 4)
    (hbarrier : ∀ y, |v y| ≤ C * (r y) ^ ((7:ℝ)/4))
    (hs : ∀ y, |v y| ≤ 1 / 4)
    (hE : ∀ y, t ^ 8 * |E y| ≤ K) (hf : ∀ y, t * |f y| ≤ K)
    (hsol : ∀ y, dv y = E y * (Real.exp (2 * v y) - 1) - f y)
    (hgrad : ∀ V D : ℝ, (∀ y, |v y| ≤ V) → (∀ y, |dv y| ≤ D) →
      |gv| ≤ L * (V / t ^ 4 + t ^ 4 * D)) :
    |v x| ≤ (128 * C) * t ^ 7 ∧
    |gv| ≤ (L * (128 * C + (K * (4 * (128 * C)) + K))) * t ^ 3 := by
  have hv := fun y => on_ball_power ht hC (hr y).1 (hr y).2 (hbarrier y)
  have hD : ∀ y, |dv y| ≤ (K * (4 * (128 * C)) + K) / t := by
    intro y
    have hexp : |Real.exp (2 * v y) - 1| ≤ 4 * (128 * C) * t ^ 7 :=
      (exp_small (hs y)).trans (by linarith [hv y])
    apply (le_div_iff₀' ht).mpr
    rw [hsol y]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans
    rw [mul_add]
    exact add_le_add (scaled_mul (m := 7) ht (hE y) hexp) (hf y)
  refine ⟨hv x, (hgrad _ _ hv hD).trans (le_of_eq ?_)⟩
  field_simp
  ring

end Transition

section Integration

variable {X : Type*} [MeasurableSpace X]

/-- The two layers of a cutoff at ε = t⁴, with separate geometric volume
bounds. The inner error is bounded by K ε. The band carries the actual
equation and product rule packaged in `Transition`, not an error bound.
Its pointwise data need not be chosen measurably. -/
structure Cutoff (μ : Measure X) (t K : ℝ) (R : X → ℝ) : Prop where
  pos : 0 < t
  measurable_sq : AEStronglyMeasurable (fun x => R x ^ 2) μ
  strips : ∃ I J : Set X, MeasurableSet I ∧ MeasurableSet J ∧
    μ.real I ≤ K * t ^ 4 ∧ μ.real J ≤ K * t ^ 4 ∧
    (∀ x ∈ I, |R x| ≤ K * t ^ 4) ∧
    (∀ x ∈ J, Nonempty (Transition t K (R x))) ∧
    (∀ x ∉ I, x ∉ J → R x = 0)

variable (μ : Measure X) [IsFiniteMeasure μ] {t K : ℝ} {R : X → ℝ}

/-- Domination by two constant functions on measurable strips. The
integrability conclusion rules out the zero-by-default convention for an
undefined Bochner integral. -/
theorem energy_estimate (c : Cutoff μ t K R) :
    Integrable (fun x => R x ^ 2) μ ∧
    (∫ x, R x ^ 2 ∂μ) ≤ K ^ 3 * t ^ 12 + K * (2 * K + 11 * K ^ 2) ^ 2 * t ^ 2 := by
  obtain ⟨I, J, hI, hJ, mi, mj, hi, hj, hout⟩ := c.strips
  let a := K * t ^ 4
  let b := (2 * K + 11 * K ^ 2) / t
  let g := I.indicator (fun _ : X => a ^ 2)
  let h := J.indicator (fun _ : X => b ^ 2)
  have gi : Integrable g μ := (integrable_const (μ := μ) (a ^ 2)).indicator hI
  have hi' : Integrable h μ := (integrable_const (μ := μ) (b ^ 2)).indicator hJ
  have gn : ∀ x, 0 ≤ g x := indicator_nonneg (fun _ _ => sq_nonneg a)
  have hn : ∀ x, 0 ≤ h x := indicator_nonneg (fun _ _ => sq_nonneg b)
  have major : ∀ x, R x ^ 2 ≤ g x + h x := by
    intro x
    by_cases xi : x ∈ I
    · apply le_add_of_le_of_nonneg _ (hn x)
      have hx : |R x| ≤ a := hi x xi
      rw [show g x = a ^ 2 from indicator_of_mem xi _]
      exact sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    by_cases xj : x ∈ J
    · apply le_add_of_nonneg_of_le (gn x)
      obtain ⟨data⟩ := hj x xj
      have hx : |R x| ≤ b := (le_div_iff₀' c.pos).mpr (transition_bound c.pos data)
      rw [show h x = b ^ 2 from indicator_of_mem xj _]
      exact sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    rw [hout x xi xj, zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (gn x) (hn x)
  have ir : Integrable (fun x => R x ^ 2) μ := by
    refine (gi.add hi').mono' c.measurable_sq (ae_of_all μ ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (R x))]
    exact major x
  refine ⟨ir, ?_⟩
  have ht := c.pos
  calc
    _ ≤ ∫ x, (g + h) x ∂μ := integral_mono ir (gi.add hi') major
    _ = μ.real I * a ^ 2 + μ.real J * b ^ 2 := by
      simp only [Pi.add_apply, integral_add gi hi']
      unfold g h
      rw [integral_indicator_const _ hI, integral_indicator_const _ hJ,
        smul_eq_mul, smul_eq_mul]
    _ ≤ K * t ^ 4 * a ^ 2 + K * t ^ 4 * b ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right mi (sq_nonneg a))
        (mul_le_mul_of_nonneg_right mj (sq_nonneg b))
    _ = _ := by
      unfold a b
      field_simp
      ring

/-- The inner layer gives O(t¹²), the transition layer O(t²), so the
squared residual norm tends to zero. -/
theorem tendsto_energy {K : ℝ} (_hK : 0 ≤ K) {R : ℕ → X → ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hc : ∀ n, Cutoff μ (t n) K (R n)) :
    Tendsto (fun n => ∫ x, (R n x)^2 ∂μ) atTop (𝓝 0) := by
  have hu : Tendsto
      (fun n => K ^ 3 * (t n)^12 + K * (2 * K + 11 * K ^ 2)^2 * (t n)^2)
      atTop (𝓝 0) := by
    simpa using ((ht.pow 12).const_mul (K ^ 3)).add
      ((ht.pow 2).const_mul (K * (2 * K + 11 * K ^ 2)^2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => (energy_estimate μ (hc n)).2)

end Integration

end Levi.Barrier

end
