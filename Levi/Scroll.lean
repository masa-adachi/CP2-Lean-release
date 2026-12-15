import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local equations and strip monodromy of an elliptic scroll

Part VI, pp. 2–4. The regular coordinates are the pair `(w, I)` of the
fiber lift and the chosen primitive on the base. A deck transformation
adds the two period increments. We work directly with these increments,
not with a formal complex torus. The final quotient counts orbits of
strip labels. Its geometric identification with components uses path
lifting and the specified monodromy.
-/

noncomputable section
namespace Levi.Scroll

open Real (sin cos log)
open scoped Real Topology

section Periods

/-- Imaginary part of the regular first integral, shifted by the real phase. -/
def phase (a : ℂ) (c : ℝ) (x : ℂ × ℂ) : ℝ :=
  (a * (x.1 - x.2)).im - c

/-- Period condition (2), including fiber periods. Replacing the
period difference by its negative gives the same condition. -/
def Compatible (a : ℂ) (L : AddSubgroup (ℂ × ℂ)) : Prop :=
  ∀ l ∈ L, ∃ n : ℤ, (a * (l.1 - l.2)).im = n * π

theorem phase_translate (a : ℂ) (c : ℝ) (x l : ℂ × ℂ) :
    phase a c (x + l) = phase a c x + (a * (l.1 - l.2)).im := by
  simp only [phase, Prod.fst_add, Prod.snd_add, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem phase_zero_iff (a : ℂ) (c : ℝ) (x : ℂ × ℂ) :
    sin (phase a c x) = 0 ↔ ∃ n : ℤ, (a * (x.1 - x.2)).im = c + n * π := by
  rw [Real.sin_eq_zero_iff]
  exact exists_congr fun n => by unfold phase; constructor <;> intro h <;> linarith

/-- Sliding along the regular plaque does not change the level. -/
theorem horizontal_invariance (a : ℂ) (c : ℝ) (x : ℂ × ℂ) (z : ℂ) :
    phase a c (x + (z,z)) = phase a c x := by
  simp [phase_translate]

theorem change_phase (a : ℂ) (ha : a ≠ 0) (c : ℝ) (x : ℂ × ℂ) :
    phase a c (x + (Complex.I * (c : ℂ) / a, 0)) = phase a 0 x := by
  rw [phase_translate]
  simp [phase, mul_div_cancel₀ _ ha, mul_div_cancel₀, ha]

theorem level_invariant {a : ℂ} {L : AddSubgroup (ℂ × ℂ)} (h : Compatible a L)
    (c : ℝ) (x l : ℂ × ℂ) (hl : l ∈ L) :
    |sin (phase a c (x + l))| = |sin (phase a c x)| := by
  obtain ⟨n, hn⟩ := h l hl
  rw [phase_translate, hn, Real.sin_add_int_mul_pi, abs_mul,
    ← Real.norm_eq_abs, norm_zpow]
  simp

/-- Absolute sine descends to a genuine quotient function. Its zero
locus is the regular scroll and its negative log supplies the barrier. -/
def level {a : ℂ} {L : AddSubgroup (ℂ × ℂ)} (h : Compatible a L)
    (c : ℝ) : (ℂ × ℂ) ⧸ L → ℝ :=
  Quotient.lift (s := QuotientAddGroup.leftRel L)
    (fun x => |sin (phase a c x)|) fun x y hxy => by
      have hl := QuotientAddGroup.leftRel_apply.mp hxy
      simpa only [add_neg_cancel_left] using (level_invariant h c x (-x + y) hl).symm

theorem level_mk {a : ℂ} {L : AddSubgroup (ℂ × ℂ)} (h : Compatible a L)
    (c : ℝ) (x : ℂ × ℂ) :
    level h c (x : (ℂ × ℂ) ⧸ L) = |sin (phase a c x)| := rfl

/-- A determinant formula for prescribing the imaginary periods along
two real-linearly independent generators, as needed in Part VI p. 4. -/
theorem prescribe_imaginary_periods {a g₁ g₂ : ℂ} (ha : a ≠ 0)
    (hdet : g₁.im * g₂.re - g₂.im * g₁.re ≠ 0) (r₁ r₂ : ℝ) :
    ∃ b : ℂ, (a * b * g₁).im = r₁ ∧ (a * b * g₂).im = r₂ := by
  let d := g₁.im * g₂.re - g₂.im * g₁.re
  let z : ℂ := ⟨(r₁ * g₂.re - r₂ * g₁.re) / d, (g₁.im * r₂ - g₂.im * r₁) / d⟩
  refine ⟨z / a, ?_⟩
  rw [mul_div_cancel₀ _ ha]
  constructor <;> simp only [Complex.mul_im, z, d] <;> field_simp <;> ring

/-- The vanishing residue sum forces as many poles of either sign,
so the set of polar fibers has even cardinality. -/
theorem balanced_residues {S : Type*} [Fintype S] (sign : S → Prop)
    [DecidablePred sign] {a : ℂ} (ha : a ≠ 0)
    (h : ∑ s : S, (if sign s then 1 / a else -(1 / a)) = (0 : ℂ)) :
    (Finset.univ.filter sign).card = (Finset.univ.filter (fun s => ¬ sign s)).card ∧
      Even (Fintype.card S) := by
  let p := Finset.univ.filter sign
  let q := Finset.univ.filter (fun s => ¬ sign s)
  have hc : p.card + q.card = Fintype.card S := by
    simpa [p, q] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ sign (fun _ => (1 : ℕ)))
  have hs : (p.card : ℂ) * (1 / a) + (q.card : ℂ) * -(1 / a) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ sign] at h
    have hp : ∑ s ∈ p, (if sign s then 1 / a else -(1 / a)) = ∑ _s ∈ p, 1 / a :=
      Finset.sum_congr rfl fun s hs => if_pos (Finset.mem_filter.mp hs).2
    have hq : ∑ s ∈ q, (if sign s then 1 / a else -(1 / a)) = ∑ _s ∈ q, -(1 / a) :=
      Finset.sum_congr rfl fun s hs => if_neg (Finset.mem_filter.mp hs).2
    rw [hp, hq] at h
    simpa [nsmul_eq_mul] using h
  rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero] at hs
  have hcard : p.card = q.card :=
    Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (one_div_ne_zero ha) hs)
  exact ⟨hcard, q.card, by rw [← hc, hcard]⟩

end Periods

section Polar

/-- Equation (4) with the sign absorbed into `a` and the constant
imaginary offset absorbed into `b`. The base coordinate is `u`. -/
def polar (a b u w : ℂ) : ℂ := u * Complex.exp (b - a * w)

/-- The plaque with real transverse coordinate `t`. -/
def plaque (a b : ℂ) (t : ℝ) (w : ℂ) : ℂ := t * Complex.exp (a * w - b)

theorem polar_plaque (a b : ℂ) (t : ℝ) (w : ℂ) :
    polar a b (plaque a b t w) w = t := by
  rw [plaque, polar, mul_assoc, ← Complex.exp_add]
  simp

theorem plaque_holomorphic (a b : ℂ) (t : ℝ) :
    Differentiable ℂ (plaque a b t) := by
  have h : Differentiable ℂ (fun w : ℂ => a * w - b) :=
    ((differentiable_const a).mul differentiable_id).sub (differentiable_const b)
  exact (differentiable_const (t : ℂ)).mul h.cexp

theorem polar_submersion (a b u w : ℂ) :
    HasDerivAt (fun v => polar a b v w) (Complex.exp (b - a * w)) u ∧
    Complex.exp (b - a * w) ≠ 0 := by
  refine ⟨?_, Complex.exp_ne_zero _⟩
  simpa only [one_mul, polar] using (hasDerivAt_id' u).mul_const (Complex.exp (b - a * w))

theorem polar_foliated (a b u w : ℂ) :
    (polar a b u w).im = 0 ↔ ∃! t : ℝ, u = plaque a b t w := by
  constructor
  · intro h
    refine ⟨(polar a b u w).re, ?_, ?_⟩
    · have he : ((polar a b u w).re : ℂ) = polar a b u w := by
        simpa only [h, Complex.ofReal_zero, zero_mul, add_zero] using
          Complex.re_add_im (polar a b u w)
      change u = plaque a b (polar a b u w).re w
      rw [plaque, he, polar, mul_assoc, ← Complex.exp_add]
      simp
    · intro t ht
      rw [ht, polar_plaque, Complex.ofReal_re]
  · rintro ⟨t, rfl, _⟩
    rw [polar_plaque, Complex.ofReal_im]

/-- Match (3) and (4) on the punctured chart, with logarithm
`L` of the base coordinate and holomorphic remainder `J`. -/
theorem polar_matches_regular {a w P L J : ℂ} {ε : ℝ} (c : ℝ)
    (he : ε = 1 ∨ ε = -1) (hP : a * P = ε * L + J) :
    (polar (ε * a) (Complex.I * (ε : ℂ) * c)
      (Complex.exp L * Complex.exp (ε * J)) w).im = 0 ↔
    sin (phase a c (w, P)) = 0 := by
  have hsq : (ε : ℂ) ^ 2 = 1 := by rcases he with rfl | rfl <;> simp
  have hex : L + ε * J + (Complex.I * (ε : ℂ) * c - ε * a * w) =
      -(ε : ℂ) * (a * (w - P) - Complex.I * (c : ℂ)) := by
    rw [mul_sub a, hP]
    rw [show -(ε : ℂ) * (a * w - (ε * L + J) - Complex.I * c) =
      L + ε * J + (Complex.I * (ε : ℂ) * c - ε * a * w) + ((ε : ℂ) ^ 2 - 1) * L by ring, hsq]
    ring
  rw [polar, ← Complex.exp_add, ← Complex.exp_add, hex, Complex.exp_im,
    mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  rcases he with rfl | rfl <;> simp [phase, Complex.I_mul_im]
  rw [← neg_sub, Real.sin_neg, neg_eq_zero]

/-- A periodic change of fiber lift multiplies the defining
holomorphic function by a nonzero real scalar. -/
theorem polar_lift_invariant (a b u w l : ℂ) (n : ℤ) (h : (a * l).im = n * π) :
    (polar a b u (w + l)).im = 0 ↔ (polar a b u w).im = 0 := by
  have hzero : (Complex.exp (-(a * l))).im = 0 := by
    rw [Complex.exp_im, Complex.neg_im, h, Real.sin_neg, Real.sin_int_mul_pi]
    simp
  have hne : (Complex.exp (-(a * l))).re ≠ 0 := by
    intro he
    exact Complex.exp_ne_zero _ (Complex.ext he hzero)
  have heq : polar a b u (w + l) = polar a b u w * Complex.exp (-(a * l)) := by
    rw [polar, polar, mul_assoc, ← Complex.exp_add, mul_add]
    ring_nf
  rw [heq, Complex.mul_im, hzero, mul_zero, zero_add, mul_eq_zero, or_iff_left hne]

theorem polar_fiber_in_closure (a b w : ℂ) :
    (0 : ℂ) ∈ closure {u : ℂ | u ≠ 0 ∧ (polar a b u w).im = 0} := by
  let f := fun t : ℝ => plaque a b t w
  have hf : Continuous f := Complex.continuous_ofReal.mul continuous_const
  have hz : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
    rw [closure_compl_singleton]; exact Set.mem_univ _
  have h := mem_closure_image hf.continuousAt hz
  have hsub : f '' ({0}ᶜ : Set ℝ) ⊆ {u : ℂ | u ≠ 0 ∧ (polar a b u w).im = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    change t ≠ 0 at ht
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (Complex.exp_ne_zero _), ?_⟩
    exact (polar_plaque a b t w).symm ▸ Complex.ofReal_im t
  simpa [f, plaque] using closure_mono hsub h

end Polar

section Barrier

/-- Negative log barrier, used only where the sine is nonzero. -/
def barrier (y : ℝ) : ℝ := -log |sin y|

theorem barrier_descends {a : ℂ} {L : AddSubgroup (ℂ × ℂ)}
    (h : Compatible a L) (c : ℝ) (x : ℂ × ℂ) :
    -log (level h c (x : (ℂ × ℂ) ⧸ L)) = barrier (phase a c x) := rfl

theorem barrier_nonneg (y : ℝ) : 0 ≤ barrier y :=
  neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) (Real.abs_sin_le_one _))

/-- Each sublevel avoids the deleted levels by a quantitative amount
and projects inside a sublevel of the base exhaustion. -/
theorem barrier_sublevel {y ψ M C : ℝ} (hy : sin y ≠ 0) (hM : M ≤ ψ)
    (hsub : ψ + barrier y ≤ C) :
    ψ ≤ C ∧ Real.exp (M - C) ≤ |sin y| := by
  refine ⟨by linarith [barrier_nonneg y], ?_⟩
  rw [← Real.exp_log (abs_pos.mpr hy), Real.exp_le_exp]
  unfold barrier at hsub
  linarith

theorem barrier_deriv {y : ℝ} (hy : sin y ≠ 0) :
    deriv barrier y = -(cos y / sin y) := by
  have he : barrier = fun u => -log (sin u) := by
    funext u
    exact congrArg Neg.neg (Real.log_abs _)
  rw [he]
  exact (((Real.hasDerivAt_sin y).log hy).neg).deriv

theorem barrier_second_deriv {y : ℝ} (hy : sin y ≠ 0) :
    deriv (deriv barrier) y = 1 / sin y ^ 2 := by
  have he : deriv barrier =ᶠ[𝓝 y] (fun u => -(cos u / sin u)) :=
    (Real.continuous_sin.continuousAt.eventually_ne hy).mono fun _ h => barrier_deriv h
  rw [he.deriv_eq, (((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hy).neg).deriv]
  rw [← neg_div, show -(-sin y * sin y - cos y * cos y) = 1 from by
    nlinarith [Real.sin_sq_add_cos_sq y]]

/-- Positivity on every nonzero tangent of the Hermitian expression
from Part VI p. 3. The scalar second derivative is proved above.
Here `q` is the base Levi coefficient and `b` is the local slope. -/
theorem levi_positive {y q : ℝ} {a b ζ η : ℂ} (hy : sin y ≠ 0)
    (hq : 0 < q) (ha : a ≠ 0) (hne : ζ ≠ 0 ∨ η ≠ 0) :
    0 < q * ‖ζ‖ ^ 2 + deriv (deriv barrier) y * ‖a * (η - b * ζ)‖ ^ 2 / 4 := by
  rw [barrier_second_deriv hy]
  by_cases hz : ζ = 0
  · have hη := hne.resolve_left (not_not.mpr hz)
    rw [hz, norm_zero, mul_zero, sub_zero]
    have hp : 0 < ‖a * η‖ := norm_pos_iff.mpr (mul_ne_zero ha hη)
    positivity
  · have hp : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
    positivity

/-- Restrict a holomorphic function to the real line in direction `d`
and differentiate its imaginary part. -/
theorem imaginary_line_deriv {F : ℂ → ℂ} {d : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℂ F (t * d)) :
    HasDerivAt (fun s : ℝ => (F (s * d)).im) ((deriv F (t * d)) * d).im t := by
  have h := hF.hasDerivAt.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const d)
  simpa [Function.comp_def, Complex.mul_I_re] using (h.mul_const (-Complex.I)).real_of_complex

/-- The two scalar derivatives of the base contribution on a line.
Only these jets of the base function enter the formula. -/
def BaseJet (ψ : ℝ → ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ x) ∧
  DifferentiableAt ℝ (deriv ψ) 0

/-- Full chain rule for the real second derivative on a line, including
the term involving the complex second derivative of the phase. -/
theorem line_second_deriv {F : ℂ → ℂ} (d : ℂ) {ψ : ℝ → ℝ}
    (hF : AnalyticAt ℂ F 0) (hy : sin (F 0).im ≠ 0) (hψ : BaseJet ψ) :
    deriv (deriv (fun t : ℝ => ψ t + barrier (F (t * d)).im)) 0 =
      deriv (deriv ψ) 0 + (1 / sin (F 0).im ^ 2) * (deriv F 0 * d).im ^ 2 +
      (-(cos (F 0).im / sin (F 0).im)) * (deriv (deriv F) 0 * d * d).im := by
  let y := fun t : ℝ => (F (t * d)).im
  let v := fun t : ℝ => (deriv F (t * d) * d).im
  have hy0 : y 0 = (F 0).im := by simp [y]
  have hne : sin (y 0) ≠ 0 := hy0.symm ▸ hy
  have hy' : HasDerivAt y (v 0) 0 :=
    imaginary_line_deriv (by simpa using hF.differentiableAt)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ F (t * d) := by
    have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ) * d) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.mul continuous_const :
        Continuous (fun t : ℝ => (t : ℂ) * d)).continuousAt (x := 0) |>.tendsto
    exact ht.eventually hF.eventually_analyticAt
  have he : deriv (fun t : ℝ => ψ t + barrier (y t)) =ᶠ[𝓝 0]
      (fun t => deriv ψ t + -(cos (y t) / sin (y t)) * v t) := by
    filter_upwards [hu, hψ.1, (Real.continuous_sin.continuousAt.comp hy'.continuousAt).eventually_ne hne]
      with t ht hψt htne
    have hyt : HasDerivAt y (v t) t := imaginary_line_deriv ht.differentiableAt
    have hb : HasDerivAt barrier (-(cos (y t) / sin (y t))) (y t) := by
      have hbar : barrier = fun u => -log (sin u) := by
        funext u
        exact congrArg Neg.neg (Real.log_abs _)
      rw [hbar]
      exact ((Real.hasDerivAt_sin (y t)).log htne).neg
    exact (hψt.hasDerivAt.add (hb.comp t hyt)).deriv
  have hv : HasDerivAt v (deriv (deriv F) 0 * d * d).im 0 := by
    have hl := (hF.deriv.differentiableAt.hasDerivAt.mul_const d)
    have hn : DifferentiableAt ℂ (fun z => deriv F z * d) ((↑(0 : ℝ)) * d) := by
      simpa only [Complex.ofReal_zero, zero_mul] using hl.differentiableAt
    simpa only [Complex.ofReal_zero, zero_mul, hl.deriv] using
      (imaginary_line_deriv (d := d) (t := 0) hn)
  have hq : HasDerivAt (fun u => -(cos u / sin u)) (1 / sin (y 0) ^ 2) (y 0) := by
    apply (((Real.hasDerivAt_cos (y 0)).div (Real.hasDerivAt_sin (y 0)) hne).neg).congr_deriv
    rw [← neg_div, show -(-sin (y 0) * sin (y 0) - cos (y 0) * cos (y 0)) = 1 from by
      nlinarith [Real.sin_sq_add_cos_sq (y 0)]]
  have hd := (hψ.2.hasDerivAt.add ((hq.comp 0 hy').mul hv)).deriv
  simp only [Function.comp_apply] at hd
  rw [he.deriv_eq, hd]
  simp only [v, hy0, Complex.ofReal_zero, zero_mul]
  ring

/-- The usual complex Levi derivative on a parameter disk at zero,
namely one quarter of the sum of the two real second derivatives. -/
def diskLevi (U : ℂ → ℝ) : ℝ :=
  (deriv (deriv (fun t : ℝ => U (t * (1 : ℂ)))) 0 +
   deriv (deriv (fun t : ℝ => U (t * Complex.I))) 0) / 4

/-- The complex second derivatives of `F` cancel between the two real
axes. This derives the local Levi formula for an analytic first integral
from real derivatives, without a pluriharmonicity hypothesis. -/
theorem diskLevi_barrier {F : ℂ → ℂ} {ψ : ℂ → ℝ} (hF : AnalyticAt ℂ F 0)
    (hy : sin (F 0).im ≠ 0) (hψ : ∀ d : ℂ, BaseJet (fun t : ℝ => ψ (t * d))) :
    diskLevi (fun z => ψ z + barrier (F z).im) =
      diskLevi ψ + (1 / sin (F 0).im ^ 2) * ‖deriv F 0‖ ^ 2 / 4 := by
  unfold diskLevi
  rw [line_second_deriv 1 hF hy (hψ 1), line_second_deriv Complex.I hF hy (hψ Complex.I)]
  simp only [mul_one, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I,
    mul_neg_one, Complex.neg_im, Complex.mul_I_im]
  rw [show ‖deriv F 0‖ ^ 2 = (deriv F 0).re ^ 2 + (deriv F 0).im ^ 2 from
    sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_im _)]
  ring

/-- Strict positivity on an arbitrary complex line with tangent `(ζ,η)`.
The base contribution `ψ` and holomorphic first integral `F` are already
restricted to this line. The hypotheses specify their base Levi derivative
and first derivative, respectively. -/
theorem diskLevi_positive {F : ℂ → ℂ} {ψ : ℂ → ℝ} {a b ζ η : ℂ} {q : ℝ}
    (hF : AnalyticAt ℂ F 0) (hy : sin (F 0).im ≠ 0)
    (hψ : ∀ d : ℂ, BaseJet (fun t : ℝ => ψ (t * d)))
    (hd : deriv F 0 = a * (η - b * ζ)) (hb : diskLevi ψ = q * ‖ζ‖ ^ 2)
    (hq : 0 < q) (ha : a ≠ 0) (hne : ζ ≠ 0 ∨ η ≠ 0) :
    0 < diskLevi (fun z => ψ z + barrier (F z).im) := by
  rw [diskLevi_barrier hF hy hψ, hd, hb, ← barrier_second_deriv hy]
  exact levi_positive hy hq ha hne

end Barrier

section Monodromy

open AddSubgroup

/-- The sum of two cyclic translation subgroups has the Bézout generator. -/
theorem sup_zmultiples (x y : ℤ) :
    zmultiples x ⊔ zmultiples y = zmultiples (Int.gcd x y : ℤ) := by
  apply le_antisymm
  · rw [sup_le_iff, zmultiples_le, zmultiples_le,
      Int.mem_zmultiples_iff, Int.mem_zmultiples_iff]
    exact ⟨Int.gcd_dvd_left, Int.gcd_dvd_right⟩
  · rw [zmultiples_le, Int.gcd_eq_gcd_ab]
    exact add_mem_sup (Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _))
      (Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _))

/-- Strip labels are integers. Fiber periods shift by multiples of `m`,
a loop around a pole by `±2`, and the two base generators by `k₁,k₂`. -/
def shifts (m k₁ k₂ : ℤ) : AddSubgroup ℤ :=
  (zmultiples m ⊔ zmultiples 2) ⊔ (zmultiples k₁ ⊔ zmultiples k₂)

theorem shifts_gcd (m k₁ k₂ : ℤ) :
    shifts m k₁ k₂ =
      zmultiples (Nat.gcd (Int.gcd m 2) (Int.gcd k₁ k₂) : ℤ) := by
  unfold shifts
  rw [sup_zmultiples m, sup_zmultiples k₁, sup_zmultiples, Int.gcd_natCast_natCast]

/-- The quotient cardinality formula, including the effect of the
small loops, without assuming that a regular complementary fiber is connected. -/
theorem strip_orbit_count (m k₁ k₂ : ℤ) :
    Nat.card (ℤ ⧸ shifts m k₁ k₂) = Nat.gcd (Int.gcd m 2) (Int.gcd k₁ k₂) := by
  rw [shifts_gcd, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod _).toEquiv,
    Nat.card_zmod]

theorem one_or_two_orbits (m k₁ k₂ : ℤ) :
    Nat.card (ℤ ⧸ shifts m k₁ k₂) = 1 ∨ Nat.card (ℤ ⧸ shifts m k₁ k₂) = 2 := by
  rw [strip_orbit_count, ← Nat.dvd_prime Nat.prime_two]
  exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right m.natAbs 2)

theorem two_orbits_iff (m k₁ k₂ : ℤ) :
    Nat.card (ℤ ⧸ shifts m k₁ k₂) = 2 ↔ 2 ∣ m ∧ 2 ∣ k₁ ∧ 2 ∣ k₂ := by
  rw [strip_orbit_count]
  have hd : Int.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m.natAbs 2
  constructor
  · intro h
    have hm : 2 ∣ Int.gcd m 2 := h ▸ Nat.gcd_dvd_left _ (Int.gcd k₁ k₂)
    have hk : 2 ∣ Int.gcd k₁ k₂ := h ▸ Nat.gcd_dvd_right (Int.gcd m 2) _
    exact ⟨(Int.natCast_dvd_natCast.mpr hm).trans Int.gcd_dvd_left,
      (Int.natCast_dvd_natCast.mpr hk).trans Int.gcd_dvd_left,
      (Int.natCast_dvd_natCast.mpr hk).trans Int.gcd_dvd_right⟩
  · rintro ⟨hm, h₁, h₂⟩
    exact Nat.dvd_antisymm ((Nat.gcd_dvd_left _ _).trans hd)
      (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hm dvd_rfl))
        (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h₁ h₂)))

/-- Changing either base-period lift by an integral number of fiber
periods leaves the actual orbit subgroup unchanged. -/
theorem shifts_change_lifts (m k₁ k₂ s t : ℤ) :
    shifts m (k₁ + m * s) (k₂ + m * t) = shifts m k₁ k₂ := by
  apply eq_of_forall_ge_iff
  intro H
  simp only [shifts, sup_le_iff, zmultiples_le]
  constructor
  · rintro ⟨⟨hm, h₂⟩, hu, hv⟩
    have hh := (zmultiples_le.mpr hm)
    refine ⟨⟨hm, h₂⟩, ?_, ?_⟩
    · simpa using H.sub_mem hu (hh (Int.mem_zmultiples_iff.mpr (dvd_mul_right m s)))
    · simpa using H.sub_mem hv (hh (Int.mem_zmultiples_iff.mpr (dvd_mul_right m t)))
  · rintro ⟨⟨hm, h₂⟩, hu, hv⟩
    have hh := (zmultiples_le.mpr hm)
    exact ⟨⟨hm, h₂⟩, H.add_mem hu (hh (Int.mem_zmultiples_iff.mpr (dvd_mul_right m s))),
      H.add_mem hv (hh (Int.mem_zmultiples_iff.mpr (dvd_mul_right m t)))⟩

end Monodromy

end Levi.Scroll
