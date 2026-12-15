import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Circle bundles and caps (Part I, pp. 9–10 and Part II, pp. 2–5)

We work with the numerical and linear-algebraic data produced by capping
and covering. The geometric construction of these data is not assumed to
have been formalized. All characteristic numbers, degrees and Betti numbers
in arithmetic formulas below are integers. Squaring and divisibility arguments
use no floating-point approximations.
-/

namespace Levi.Caps

section Degrees

variable {e h k b m χ d : ℤ}

/-- The almost-complex identity with its denominator cleared. -/
def capIdentity (e h χ : ℤ) : Prop :=
  (e - h)^2 = e * (2 * (χ - h) + 3 * e.sign)

/-- A nontrivial finite cover cannot obey the same rank-one cap formula
with all three numerical inputs scaling by the degree. -/
theorem cap_scaling_impossible (he : e ≠ 0) (hd : 1 < d)
    (h₀ : capIdentity e h χ) (h₁ : capIdentity (d*e) (d*h) (d*χ)) : False := by
  have hd' : 0 < d := by omega
  unfold capIdentity at h₀ h₁
  have hprod : 3 * d * (d-1) * e * e.sign = 0 := by
    have hsign : (d*e).sign = e.sign := by
      rcases lt_or_gt_of_ne he with hn | hp
      · rw [Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg hd' hn),
          Int.sign_eq_neg_one_of_neg hn]
      · rw [Int.sign_eq_one_of_pos (Int.mul_pos hd' hp), Int.sign_eq_one_of_pos hp]
    rw [hsign] at h₁
    linear_combination h₁ - d^2 * h₀
  have hs : e.sign ≠ 0 := by
    rcases lt_or_gt_of_ne he with hn | hp
    · rw [Int.sign_eq_neg_one_of_neg hn]; decide
    · rw [Int.sign_eq_one_of_pos hp]; decide
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by decide) hd'.ne') (by omega)) he) hs hprod

/-- Relations obtained from the cover of degree d. The letters X₂, A₂, B₂
denote the second Betti numbers upstairs, while degA and degB are degrees
of the two cap maps. -/
structure Cover (e h χ k : ℤ) where
  d : ℤ
  nontrivial : 1 < d
  X₂ : ℤ
  A₂ : ℤ
  B₂ : ℤ
  degA : ℤ
  degB : ℤ
  big : 2 < X₂
  rank_sum : A₂ + B₂ = X₂ + 2
  rank_positive : 1 ≤ B₂
  degrees : degA + degB = 1
  evaluate : degB * e = k^2
  injectA : degA ≠ 0 → X₂ ≤ A₂
  injectB : degB ≠ 0 → X₂ ≤ B₂
  extra : k = 0 → degA = 1 → X₂ + 1 ≤ A₂
  lifted : B₂ = 1 → capIdentity (d*e) (d*h) (d*χ)

/-- The degree and Euler number determination. -/
theorem degrees (C : Cover e h χ k) (he : e ≠ 0) (hc : capIdentity e h χ) :
    C.degA = 0 ∧ C.degB = 1 ∧ e = k^2 ∧ k ≠ 0 := by
  have hr := C.rank_sum
  have hb := C.big
  have hp := C.rank_positive
  have hsum := C.degrees
  have heval := C.evaluate
  have hB : C.degB ≠ 0 := by
    intro hB
    have hk : k = 0 := by
      rw [hB, zero_mul] at heval
      exact pow_eq_zero heval.symm
    have hx := C.extra hk (by omega)
    exact cap_scaling_impossible he C.nontrivial hc (C.lifted (by omega))
  have hA : C.degA = 0 := by
    by_contra hA
    have hi := C.injectA hA
    have hj := C.injectB hB
    omega
  have hB' : C.degB = 1 := by omega
  rw [hB', one_mul] at heval
  exact ⟨hA, hB', heval, fun hz => he (by rw [heval,hz]; decide)⟩

theorem divides_normal (hk : k ≠ 0) (he : e = k^2) (hg : e ∣ m*k) : |k| ∣ m := by
  rw [he, sq] at hg
  exact (abs_dvd k m).mpr ((mul_dvd_mul_iff_right hk).mp hg)

/-- The integer quotient q is determined by its square and nonnegativity. -/
theorem quotient_alternatives {q : ℤ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hs : q^2 = 9 - 4*b) : (b = 0 ∧ q = 3) ∨ (b = 2 ∧ q = 1) := by
  have hu : q ≤ 3 := by nlinarith
  interval_cases q <;> norm_num at hs <;> omega

/-- The doubly cleared square equation suffices. Divisibility of squares
forces divisibility of their integer roots. -/
theorem square_alternatives {n : ℤ} (hn : 0 < n) (hb : 0 ≤ b) (hmw : e ≤ h)
    (hs : (h-e)^2 = n^2 * (9-4*b)) :
    (b = 0 ∧ h = e+3*n) ∨ (b = 2 ∧ h = e+n) := by
  obtain ⟨q,hq⟩ : n ∣ h-e := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,hs⟩
  have hq0 : 0 ≤ q := by
    apply Int.le_of_mul_le_mul_left _ hn
    rw [mul_zero, ← hq]
    omega
  rw [hq, mul_pow] at hs
  have hsq := Int.eq_of_mul_eq_mul_left (pow_ne_zero 2 hn.ne') hs
  rcases quotient_alternatives hb hq0 hsq with ⟨hb',hq'⟩ | ⟨hb',hq'⟩
  · rw [hq'] at hq
    left; omega
  · rw [hq'] at hq
    right; omega

theorem cap_alternatives (C : Cover e h χ k) (he : e ≠ 0)
    (hc : capIdentity e h χ) (hχ : χ = 3+h-2*b)
    (hb : 0 ≤ b) (hmw : e ≤ h) (hg : e ∣ m*k) :
    0 < e ∧ e = |k|^2 ∧ |k| ∣ m ∧
      ((b = 0 ∧ h = e+3*|k|) ∨ (b = 2 ∧ h = e+|k|)) := by
  obtain ⟨_, _, hek, hk⟩ := degrees C he hc
  have hen : e = |k|^2 := by rw [sq_abs,hek]
  have hpos : 0 < e := hek.symm ▸ sq_pos_of_ne_zero hk
  refine ⟨hpos, hen, divides_normal hk hek hg,
    square_alternatives (abs_pos.mpr hk) hb hmw ?_⟩
  unfold capIdentity at hc
  rw [hχ, Int.sign_eq_one_of_pos hpos] at hc
  rw [← hen]
  nlinarith only [hc]

end Degrees

section Restrictions

open Module

variable {𝕜 V Z : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup Z]

/-- Cohomological input of Part II, pp. 2–3. The target of the pairing
can be any additive group, so no choice of complex conjugation is needed. -/
structure Restrictions (𝕜 V Z : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup Z] where
  A : Submodule 𝕜 V
  B : Submodule 𝕜 V
  W : Submodule 𝕜 V
  L : Submodule 𝕜 V
  PA : Submodule 𝕜 V
  PB : Submodule 𝕜 V
  A_mem : PA ≤ A
  B_mem : PB ≤ B
  intersection : A ⊓ B = W
  spanning : PA ⊔ PB = L
  pair : V → V → Z
  additive : ∀ x y z, pair (x+y) z = pair x z + pair y z
  orthogonal : ∀ x ∈ W, ∀ y ∈ L, pair x y = 0
  capB : ∀ x ∈ PB, ∀ y ∈ B, pair x y = 0

namespace Restrictions

variable (R : Restrictions 𝕜 V Z)

/-- Decompose the first vector into restrictions of compactly supported
classes. The term from A belongs to the intersection. -/
theorem isotropic : ∀ x ∈ R.B ⊓ R.L, ∀ y ∈ R.B ⊓ R.L, R.pair x y = 0 := by
  intro x hx y hy
  obtain ⟨a, ha, b, hb, hsum⟩ :=
    Submodule.mem_sup.mp (show x ∈ R.PA ⊔ R.PB by rw [R.spanning]; exact hx.2)
  have hw : a ∈ R.W := by
    rw [← R.intersection]
    have hAB : a+b ∈ R.B := hsum.symm ▸ hx.1
    have hsub := R.B.sub_mem hAB (R.B_mem hb)
    rw [add_sub_cancel_right] at hsub
    exact ⟨R.A_mem ha, hsub⟩
  rw [← hsum, R.additive, R.orthogonal a hw y hy.2, R.capB b hb y hy.1, zero_add]

theorem rational_case (hw : R.W = ⊥) (hl : R.L = ⊤) : R.PA = R.A := by
  refine le_antisymm R.A_mem ?_
  intro x hx
  obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp
    (show x ∈ R.PA ⊔ R.PB by rw [R.spanning, hl]; exact Submodule.mem_top)
  have hbA : b ∈ R.A := by
    have ht := R.A.sub_mem hx (R.A_mem ha)
    rw [← hsum, add_sub_cancel_left] at ht
    exact ht
  have hb0 : b ∈ (⊥ : Submodule 𝕜 V) := by
    rw [← hw, ← R.intersection]
    exact ⟨hbA, R.B_mem hb⟩
  rw [Submodule.mem_bot] at hb0
  rw [hb0, add_zero] at hsum
  exact hsum ▸ ha

variable [FiniteDimensional 𝕜 V]

/-- The intersection with any definite summand is trivial. -/
theorem inertia (P : Submodule 𝕜 V)
    (hp : ∀ x ∈ P, R.pair x x = 0 → x = 0) :
    finrank 𝕜 ↥(R.B ⊓ R.L) + finrank 𝕜 P ≤ finrank 𝕜 V := by
  have hz : (R.B ⊓ R.L) ⊓ P = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    exact hp x hx.2 (R.isotropic x hx.1 x hx.1)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hz, finrank_bot, add_zero]
  exact Submodule.finrank_le _

theorem intersection_bound
    (hc : finrank 𝕜 R.L + finrank 𝕜 R.W = finrank 𝕜 V) :
    finrank 𝕜 R.B ≤ finrank 𝕜 ↥(R.B ⊓ R.L) + finrank 𝕜 R.W := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq R.B R.L
  have hs := Submodule.finrank_le (R.B ⊔ R.L)
  omega

/-- KPW's signature and the Euler characteristic identities enter as
input. The inertia and lower dimension estimates are derived. -/
theorem signature_bound {D b h n dX dB χX χB : ℤ} (hD : 0 < D)
    (P Q : Submodule 𝕜 V)
    (hp : ∀ x ∈ P, R.pair x x = 0 → x = 0)
    (hq : ∀ x ∈ Q, R.pair x x = 0 → x = 0)
    (hc : finrank 𝕜 R.L + finrank 𝕜 R.W = finrank 𝕜 V)
    (hsplit : finrank 𝕜 P + finrank 𝕜 Q = finrank 𝕜 V)
    (hsig : |(finrank 𝕜 P : ℤ) - finrank 𝕜 Q| = 4*D*n)
    (hdim : (finrank 𝕜 V : ℤ) = 3*D*h)
    (hX : dX - 2*(finrank 𝕜 R.W : ℤ) = 3*χX)
    (hB : dB - 2*(finrank 𝕜 R.B : ℤ) = 3*χB)
    (hχ : χB - χX = -2*D*b)
    (hinj : dX ≤ dB) :
    3*(h-2*b) ≥ 4*n := by
  have ha := R.inertia P hp
  have hb := R.inertia Q hq
  have hi := R.intersection_bound hc
  have lower : 3*D*b ≤ (finrank 𝕜 R.B : ℤ) - finrank 𝕜 R.W := by linarith only [hX, hB, hχ, hinj]
  have upper : 2*(finrank 𝕜 ↥(R.B ⊓ R.L) : ℤ) + 4*D*n ≤ 3*D*h := by
    rcases abs_choice ((finrank 𝕜 P : ℤ) - finrank 𝕜 Q) with hs | hs <;> omega
  have final : 2*(3*D*b) + 4*D*n ≤ 3*D*h := by omega
  apply Int.le_of_mul_le_mul_left _ hD
  linarith only [final]

end Restrictions

end Restrictions

section Parity

variable {e h k b m n χ : ℤ}

/-- Evaluate the cleared Thom identity on integral degree-two cup products.
Their evaluations a on the zero section generate the unit ideal. The
characteristic condition gives even values of the Chern class. This proof
avoids dividing integral cohomology classes by k. -/
theorem parity_of_evaluations (S : Set ℤ)
    (hprim : 1 ∈ AddSubgroup.closure S)
    (hthom : ∀ a ∈ S, ∃ c : ℤ, 2 ∣ c ∧ e*c = (e+h-3*k)*a) :
    2*e ∣ e+h-3*k := by
  have aux : ∀ a ∈ AddSubgroup.closure S, 2*e ∣ (e+h-3*k)*a := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, ⟨t, rfl⟩, he⟩ := hthom x hx
      exact ⟨t, by rw [← he]; ring⟩
    | one => rw [mul_zero]; exact dvd_zero _
    | mul _ _ _ _ h₁ h₂ => rw [mul_add]; exact dvd_add h₁ h₂
    | inv _ _ hx => rw [mul_neg]; exact dvd_neg.mpr hx
  simpa using aux 1 hprim

theorem signature_threshold (hn : 0 < n) (hs : 3*(n^2+n-2*2) ≥ 4*n) :
    3 ≤ n := by
  by_contra h
  have hu : n ≤ 2 := by omega
  interval_cases n <;> norm_num at hs

/-- In the second alternative the parity restriction gives n dividing 1
or 2 depending on orientation. -/
theorem parity_small (hn : 0 < n) (habs : n = |k|) (he : e = n^2)
    (hh : h = e+n) (hp : 2*e ∣ e+h-3*k) : n ≤ 2 := by
  obtain ⟨t, ht⟩ := hp
  rw [hh, he] at ht
  rcases abs_choice k with hpos | hneg
  · have hk : k = n := by omega
    rw [hk] at ht
    have hd : n ∣ 1 := by
      refine ⟨1-t, Int.eq_of_mul_eq_mul_left (a := 2*n) (by omega) ?_⟩
      linarith only [ht]
    have := Int.le_of_dvd (by decide) hd
    omega
  · have hk : k = -n := by omega
    rw [hk] at ht
    apply Int.le_of_dvd (by decide : (0:ℤ) < 2)
    refine ⟨t-1, Int.eq_of_mul_eq_mul_left (a := 2*n) (by omega) ?_⟩
    linarith only [ht]

theorem parity_negative (hn : 0 < n) (hk : k = -n) (he : e = n^2)
    (hh : h = e + 3*n) (hp : 2*e ∣ e+h-3*k) : n ∣ 3 := by
  obtain ⟨t, ht⟩ := hp
  rw [hh, he, hk] at ht
  refine ⟨t-1, Int.eq_of_mul_eq_mul_left (a := 2*n) (by omega) ?_⟩
  linarith only [ht]

/-- Combine the degree, Chern, Milnor–Wood, Gysin, signature and parity
constraints. The signature and parity inputs have separate proofs above.
In the application h = 2g - 2 and b is the first Betti number of side B. -/
theorem circle_bundle (C : Cover e h χ k) (he : e ≠ 0)
    (hc : capIdentity e h χ) (hχ : χ = 3+h-2*b)
    (hb : 0 ≤ b) (hmw : e ≤ h) (hg : e ∣ m*k)
    (hsig : 3*(h-2*b) ≥ 4*|k|) (hp : 2*e ∣ e+h-3*k) :
    0 < e ∧ e = |k|^2 ∧ |k| ∣ m ∧ b = 0 ∧ h = |k|^2 + 3*|k| ∧
      (k < 0 → |k| ∣ 3) := by
  obtain ⟨he₀, heq, hdiv, halt⟩ := cap_alternatives C he hc hχ hb hmw hg
  have hn : 0 < |k| := by
    apply abs_pos.mpr
    intro hz
    rw [hz, abs_zero] at heq
    nlinarith
  refine ⟨he₀, heq, hdiv, ?_⟩
  rcases halt with ⟨hb₀, hh⟩ | ⟨hb₂, hh⟩
  · refine ⟨hb₀, by rw [hh, heq], fun hk => ?_⟩
    exact parity_negative hn (by rw [abs_of_neg hk, neg_neg]) heq hh hp
  · have hu := parity_small hn rfl heq hh hp
    rw [hh, heq, hb₂] at hsig
    have hl := signature_threshold hn hsig
    omega

end Parity

section ModPrime

open Module

/-- The rank of the restriction lattice exceeds half the ambient rank
even before applying the parity argument. -/
theorem restriction_rank {g b h n : ℤ} (hh : h = 2*g - 2)
    (hn : 0 < n) (hs : 3*(h-2*b) ≥ 4*n) :
    g < 2*g-b := by omega

/-- A nondegenerate pairing cannot vanish identically on a subspace
of dimension greater than half the total dimension. This argument works
over an arbitrary field, including characteristic two. -/
theorem nonisotropic_of_rank {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (U P : Submodule 𝕜 V) (pair : V → V → 𝕜)
    (hr : finrank 𝕜 V < 2 * finrank 𝕜 U)
    (hd : finrank 𝕜 U + finrank 𝕜 P = finrank 𝕜 V)
    (ho : ∀ v, (∀ u ∈ U, pair v u = 0) → v ∈ P) :
    ∃ u ∈ U, ∃ v ∈ U, pair u v ≠ 0 := by
  by_contra hn
  have hsub : U ≤ P := by
    intro v hv
    apply ho
    intro u hu
    exact by_contradiction fun h => hn ⟨v, hv, u, hu, h⟩
  have hle := Submodule.finrank_mono hsub
  omega

end ModPrime

/-- If the evaluation pairing is nonzero modulo every prime, the evaluations
generate the integral lattice. We use the least positive element of the span. -/
theorem primitive_of_nonisotropic (S : Set ℤ)
    (h : ∀ p : ℕ, p.Prime → ∃ a ∈ S, ¬ (p : ℤ) ∣ a) :
    1 ∈ AddSubgroup.closure S := by
  classical
  let G := AddSubgroup.closure S
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ G := by
    obtain ⟨a, ha, hn⟩ := h 2 Nat.prime_two
    have ha₀ : a ≠ 0 := fun hz => hn (by rw [hz]; exact dvd_zero _)
    have haG : a ∈ G := AddSubgroup.subset_closure ha
    refine ⟨a.natAbs, by omega, ?_⟩
    rcases lt_or_gt_of_ne ha₀ with hneg | hpos
    · rw [show (a.natAbs : ℤ) = -a by omega]
      exact G.neg_mem haG
    · rw [Int.natAbs_of_nonneg hpos.le]; exact haG
  let n := Nat.find hex
  obtain ⟨hn,hG⟩ : 0 < n ∧ (n : ℤ) ∈ G := Nat.find_spec hex
  by_cases hn1 : n = 1
  · simpa [hn1] using hG
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨a,ha,hno⟩ := h p hp
  have hnz : 0 < (n : ℤ) := by omega
  have hrem : a % n ∈ G := by
    rw [Int.emod_def, mul_comm]
    apply G.sub_mem (AddSubgroup.subset_closure ha)
    simpa using G.zsmul_mem hG (a / n)
  have hr₀ := Int.emod_nonneg a hnz.ne'
  have hr₁ := Int.emod_lt_of_pos a hnz
  have hr₂ : a % n ≠ 0 := fun hz =>
    hno (dvd_trans (Int.ofNat_dvd.mpr hd) (Int.dvd_iff_emod_eq_zero.mpr hz))
  have hl : n ≤ (a % n).toNat := Nat.find_min' hex
    ⟨by omega, by rw [Int.toNat_of_nonneg hr₀]; exact hrem⟩
  omega

section Tower

/-- The Betti-number comparison in covers pulled back from the capped group. -/
theorem cover_ranks {d h b₁ b₂ : ℤ} (htransfer : 1 ≤ b₂)
    (heuler : b₁ = 1 + b₂ + d*h) (hboundary : b₁ ≤ 2+d*h) :
    b₂ = 1 ∧ b₁ = 2+d*h := by omega

/-- A tower whose systole increases after every two steps separates every
nontrivial element. Here 'length' means rank in the discrete downstairs
length spectrum. The containment step is the homology-cover input. -/
theorem tower_kernel {G : Type*} [Group G] (J : Subgroup G)
    (tower : ℕ → Subgroup G) (length : G → ℕ) (sys : ℕ → ℕ)
    (hbase : J ≤ tower 0) (hstep : ∀ i, J ≤ tower i → J ≤ tower (i+1))
    (hmin : ∀ i, ∀ x ∈ tower i, x ≠ 1 → sys i ≤ length x)
    (hrise : ∀ i, sys i < sys (i+2)) :
    J = ⊥ := by
  have hinc : ∀ i, J ≤ tower i := by
    intro i
    induction i with
    | zero => exact hbase
    | succ i ih => exact hstep i ih
  have hu : ∀ n, n ≤ sys (2*n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h := hrise (2*n)
      rw [Nat.mul_succ]
      omega
  apply le_bot_iff.mp
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hne
  have hl := hu (length x+1)
  have hb := hmin (2*(length x+1)) x (hinc _ hx) hne
  omega

/-- In the split surface cover of degree l² the first Betti number cannot
be 2+l*h for l greater than 1 when the second Betti number is nonnegative. -/
theorem finite_fiber_exclusion {l h b₁ b₂ : ℤ} (hl : 1 < l) (hh : 2 ≤ h)
    (hb : 0 ≤ b₂) (heuler : 1-b₁+b₂ = -(l^2*h)) (hrank : b₁ = 2+l*h) : False := by
  have hl' : 1 ≤ l*(l-1) := by nlinarith
  have hineq := Int.mul_le_mul_of_nonneg_left hl' (show 0 ≤ h by omega)
  nlinarith only [hb, heuler, hrank, hineq, hh]

/-- The order is encoded by a natural number, with zero for infinite order.
The two implications are the Hopf and finite-cover consequences used on p. 5. -/
theorem fiber_order {l : ℕ} {g h : ℤ} (hg : 2 ≤ g) (hh : h = 2*g-2)
    (hinfinite : l = 0 → 2*g ≤ 1)
    (hfinite : 1 < l → ∃ b₁ b₂ : ℤ, 0 ≤ b₂ ∧
      1-b₁+b₂ = -((l:ℤ)^2*h) ∧ b₁ = 2+(l:ℤ)*h) :
    l = 1 := by
  have hne : l ≠ 0 := by intro hz; have := hinfinite hz; omega
  by_contra hno
  obtain ⟨_,_,hb,he,hr⟩ := hfinite (by omega)
  exact finite_fiber_exclusion (l := (l:ℤ)) (h := h) (by omega) (by omega) hb he hr

end Tower

end Levi.Caps
