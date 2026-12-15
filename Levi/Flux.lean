import Levi.Integration

/-!
# A second cancellation and a finite-cut estimate for Part V

Write the local lift as η = a e in a smooth frame e of a splitting of
restriction to the complex line tangent to a plaque. Then η ∧ dη = a² e ∧ de.
In particular the derivative of the scalar coefficient a drops out.
For a cutoff θ test Stokes with **θ² Ξ**. The term involving P − Ψ
is absorbed by the negative energy of the very same tensor. There is no
assumption of square integrability of a derivative of η.

The results concern local differential-algebra data and explicit analytic
hypotheses. Constructing a metric, a reference connection, and cutoff
functions on an actual foliation remains a geometric task.
-/

noncomputable section
open MeasureTheory Filter Topology
open Levi.Forms Levi.Chern Levi.Integration Levi.Transgression
open Levi.Transgression.Calculus

namespace Levi.Flux

variable {R W : Type*} [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

theorem lift_cancellation (D : Calculus R) {a e : R}
    (ha : D.s a = a) (he : D.s e = -e) :
    a * e * D.d (a * e) = a ^ 2 * (e * D.d e) := by
  have had : D.s (D.d a) = -D.d a := by rw [D.sd, ha]
  rw [D.d_mul, ha, mul_add, mul_assoc a e (D.d a * e),
    D.repeat_odd he had, mul_zero, zero_add, ← mul_assoc (a * e) a,
    ← D.central ha (a * e), pow_two, ← mul_assoc, mul_assoc]

theorem density_energy (j : Jet) :
    j.density = j.residual ^ 2 - j.H.energy - j.torsion := by
  rw [j.subtract_square, ← j.trace_H]
  unfold Herm.wedge Herm.trace Herm.energy
  ring

theorem energy_nonneg (H : Herm) : 0 ≤ H.energy := by
  unfold Herm.energy
  positivity

variable {j : Jet} {L : Frame R W j} {r t Z : ℝ}

/-- Conditions localized near the deleted set, with the covector L.b = dt.
The coefficient a is a function germ, z its scalar value. -/
structure Lift (L : Frame R W j) where
  a : R
  e : R
  u : R
  v : R
  z : ℂ
  ha : L.D.s a = a
  he : L.D.s e = -e
  hu : L.D.s u = u
  hv : L.D.s v = v
  eval : L.ev a = algebraMap ℂ W z
  closed : L.D.p L.b = 0
  lifted : L.η = a * e
  vertical : L.D.p L.f - L.η = u * L.b
  reference : L.B = v * L.b

namespace Lift

variable (A : Lift L)

include A in
theorem ref_zero : L.ref = 0 := by
  have hd : L.D.d L.b = 0 := by
    rw [d, LinearMap.add_apply, A.closed, L.hqb, add_zero]
  rw [Frame.ref, A.reference, L.D.P_vertical_sq A.hv L.hb hd]
  simp [Frame.coeff]

theorem primitive :
    L.ev L.xi =
      (-2 * Complex.I) • (A.z • (L.ev A.e * L.F.form j.H)) +
      (A.z ^ 2) • (L.ev A.e * L.ev (L.D.d A.e)) := by
  unfold Frame.xi
  rw [A.reference, L.D.Xi_adapted L.hh L.hb L.hph A.closed L.hqb L.hpc
    A.hu A.hv A.vertical, A.lifted, lift_cancellation L.D A.ha A.he,
    map_add, map_smul, map_mul, map_sub, L.E.curvature, L.E.psi, L.F.form_diff,
    map_mul, map_mul, map_pow, A.eval, map_mul, ← Algebra.smul_def,
    smul_mul_assoc, ← map_pow, ← Algebra.smul_def]
  rfl

/-- Two bounds on smooth local coefficients after contraction with dθ.
The first tests the operator on arbitrary Hermitian matrices. Neither
involves a or its derivative. Constants may be included in t. -/
structure Control (C : L.Cut r) (t Z : ℝ) where
  m : ℝ
  ge : 1 ≤ m
  weighted : m * ‖A.z‖ ≤ Z
  test : ∀ H : Herm, ‖L.rep (L.ev (L.D.d C.χ) * (L.ev A.e * L.F.form H))‖ ≤
    t * m * Real.sqrt H.energy
  smooth : ‖L.rep (L.ev (L.D.d C.χ) * (L.ev A.e * L.ev (L.D.d A.e)))‖ ≤ t * m

variable {A} {C : L.Cut r}

theorem flux_refined (B : A.Control C t Z) (ht : 0 ≤ t) :
    C.flux ≤ 2 * t * Z * Real.sqrt j.H.energy + t * Z * ‖A.z‖ := by
  have hz := B.weighted
  rw [Frame.Cut.flux, Frame.coeff, map_mul, A.primitive,
    mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, map_add,
    map_smul, map_smul, map_smul]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (B.test _) (norm_nonneg _)) (by norm_num))
    calc
      _ = 2 * t * (B.m * ‖A.z‖) * Real.sqrt j.H.energy := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (by positivity)) (Real.sqrt_nonneg _)
  · rw [norm_smul, norm_pow]
    apply le_trans (mul_le_mul_of_nonneg_left B.smooth (sq_nonneg _))
    rw [show ‖A.z‖ ^ 2 * (t * B.m) = t * (B.m * ‖A.z‖) * ‖A.z‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz ht) (norm_nonneg _)

theorem flux_bound (B : A.Control C t Z) (ht : 0 ≤ t) :
    C.flux ≤ 2 * t * Z * Real.sqrt j.H.energy + t * Z ^ 2 := by
  have hz : ‖A.z‖ ≤ Z :=
    (le_mul_of_one_le_left (norm_nonneg _) B.ge).trans B.weighted
  have hZ := (norm_nonneg _).trans hz
  apply le_trans (flux_refined B ht)
  rw [sq Z, ← mul_assoc t Z Z]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))

/-- Four times the coefficient of the nondegenerate exterior product
of the lift frame with the transverse differential, in a unitary coframe. -/
def pair (V : Lift L) : ℂ :=
  L.rep (L.ev (V.e * L.b) * (L.F.t * L.F.r))

theorem pair_formula (V : Lift L) :
    V.z * V.pair = ((j.u : ℂ) + j.v * Complex.I) * 4 := by
  have hc : L.D.cov L.f L.b = V.a * (V.e * L.b) := by
    have h := sub_eq_iff_eq_add.mp V.vertical
    rw [cov, V.closed, zero_add, h, add_mul, mul_assoc V.u,
      L.D.odd_sq L.hb, mul_zero, zero_add, V.lifted, mul_assoc]
  have he := L.E.covariant
  rw [hc, map_mul, V.eval, ← Algebra.smul_def, Coframe.deriv] at he
  have hr := congrArg (fun b => L.rep (b * (L.F.t * L.F.r))) he
  simpa only [pair, smul_mul_assoc, L.F.volume, map_smul, L.volume,
      smul_eq_mul, mul_one] using hr

theorem torsion_formula (V : Lift L) :
    4 * j.torsion = j.l ^ 2 * ‖V.pair‖ ^ 2 * ‖V.z‖ ^ 2 := by
  have hr := congrArg (fun z : ℂ => ‖z‖ ^ 2) V.pair_formula
  dsimp only at hr
  rw [norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.sq_norm (↑j.u + ↑j.v * Complex.I), Complex.normSq_apply] at hr
  norm_num at hr
  unfold Jet.torsion
  linarith only [congrArg (fun x : ℝ => x * j.l ^ 2) hr]

theorem mass (V : Lift L) (h : 4 ≤ j.l ^ 2 * ‖V.pair‖ ^ 2) :
    ‖V.z‖ ^ 2 ≤ j.torsion := by
  linarith only [V.torsion_formula, mul_le_mul_of_nonneg_right h (sq_nonneg ‖V.z‖)]


end Lift

/-- Square the cutoff in the germ algebra before applying Stokes. -/
def square (C : L.Cut r) : L.Cut (r ^ 2) where
  χ := C.χ * C.χ
  even := by rw [map_mul, C.even]
  value := by rw [map_mul, C.value, Complex.ofReal_pow, map_pow, pow_two]

theorem square_flux (C : L.Cut r) :
    (square C).flux = 2 * r * C.flux := by
  have hd : L.D.d (C.χ * C.χ) = C.χ * L.D.d C.χ + C.χ * L.D.d C.χ := by
    rw [L.D.d_mul, C.even, L.D.central C.even]
  unfold Frame.Cut.flux Frame.coeff
  dsimp only [square]
  rw [hd, add_mul, mul_assoc C.χ, map_add, map_mul, C.value, ← Algebra.smul_def,
    map_add, map_smul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- On the compact core θ is 1 with zero differential. Elsewhere use an
adapted frame. No splitting or adapted form is needed at singularities in
the core. -/
def Controlled (C : L.Cut r) (t Z : ℝ) : Prop :=
  (r = 1 ∧ L.ev (L.D.d C.χ) = 0) ∨ ∃ A : Lift L, Nonempty (A.Control C t Z)

/-- The negative curvature energy absorbs the only occurrence of H in
the flux. The remaining weighted error depends on the first derivative
of the metric through η. Neither the flux nor H needs a global integral. -/
theorem pointwise {C : L.Cut r} (h : Controlled C t Z) (ht : 0 ≤ t)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    L.ref + (square C).exactCoeff ≤ (r * j.residual) ^ 2 + (4 * t ^ 2 + 2 * t) * Z ^ 2 := by
  have hid := (square C).identity
  rw [square_flux, density_energy] at hid
  have hn := j.torsion_nonneg
  rcases h with ⟨rfl, hd⟩ | ⟨A, ⟨B⟩⟩
  · have hz : C.flux = 0 := by
      rw [Frame.Cut.flux, Frame.coeff, map_mul, hd, zero_mul, map_zero, Complex.zero_re]
    rw [hz] at hid
    have h0 : 0 ≤ (4 * t ^ 2 + 2 * t) * Z ^ 2 := by positivity
    linarith only [hid, hn, energy_nonneg j.H, h0]
  · rw [A.ref_zero] at hid ⊢
    have hb := mul_le_mul_of_nonneg_left (Lift.flux_bound B ht)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.1)
    have hs := sq_nonneg (r * Real.sqrt j.H.energy - 2 * t * Z)
    rw [sub_sq, mul_pow r, Real.sq_sqrt (energy_nonneg _)] at hs
    have he := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg ht (sq_nonneg Z))
    linarith only [hid, hb, hs, he, mul_nonneg (sq_nonneg r) hn]

section Integral

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : ℝ}
    {J : Y → Jet} {F : ∀ y, Frame R W (J y)}
    {θ A : Y → ℝ} {C : ∀ y, (F y).Cut (θ y)}

/-- A single compactly supported test suffices to get a quantitative
estimate. The metric is allowed to have a nonzero trace residual. -/
theorem finite_cut (ir : Integrable (fun y => (F y).ref) μ)
    (chern : (∫ y, (F y).ref ∂μ) = cw s)
    (ia : Integrable (fun y => A y ^ 2) μ)
    (ierr : Integrable (fun y => (θ y * (J y).residual) ^ 2) μ)
    (ht : 0 ≤ t) (hr : ∀ y, θ y ∈ Set.Icc (0 : ℝ) 1)
    (bound : ∀ y, Controlled (C y) t (A y))
    (stokes : ExactIntegral μ fun y => (square (C y)).exactCoeff) :
    cw s ≤ (∫ y, (θ y * (J y).residual) ^ 2 ∂μ) +
      (4 * t ^ 2 + 2 * t) * ∫ y, A y ^ 2 ∂μ := by
  have h := integral_mono (ir.add stokes.integrable)
    (ierr.add (ia.const_mul (4 * t ^ 2 + 2 * t))) (fun y => pointwise (bound y) ht (hr y))
  simp only [Pi.add_apply] at h
  rw [integral_add ir stokes.integrable, stokes.zero, add_zero, chern,
      integral_add ierr (ia.const_mul _), integral_const_mul] at h
  exact h

/-- Approximation version. The jet, the frames and the envelope can
all vary with the scale, with no convergence of metrics required. -/
theorem approximate {J : ℕ → Y → Jet} {F : ∀ n y, Frame R W (J n y)}
    {θ A : ℕ → Y → ℝ} {C : ∀ n y, (F n y).Cut (θ n y)}
    {t : ℕ → ℝ}
    (ir : ∀ n, Integrable (fun y => (F n y).ref) μ)
    (chern : ∀ n, (∫ y, (F n y).ref ∂μ) = cw s)
    (ia : ∀ n, Integrable (fun y => A n y ^ 2) μ)
    (ierr : ∀ n, Integrable (fun y => (θ n y * (J n y).residual) ^ 2) μ)
    (ht : ∀ n, 0 ≤ t n) (hr : ∀ n y, θ n y ∈ Set.Icc (0 : ℝ) 1)
    (bound : ∀ n y, Controlled (C n y) (t n) (A n y))
    (stokes : ∀ n, ExactIntegral μ fun y => (square (C n y)).exactCoeff)
    (err : Tendsto (fun n => ∫ y, (θ n y * (J n y).residual) ^ 2 ∂μ) atTop (𝓝 0))
    (cost : Tendsto (fun n => (4 * t n ^ 2 + 2 * t n) * ∫ y, A n y ^ 2 ∂μ) atTop (𝓝 0)) :
    s ≤ 0 := by
  apply nonpos_of_cw
  have h := ge_of_tendsto (err.add cost) (Eventually.of_forall fun n =>
    finite_cut (ir n) (chern n) (ia n) (ierr n) (ht n) (hr n) (bound n) (stokes n))
  rwa [zero_add] at h

/-- Geometric inputs for a single metric. In place of the two global
energy bounds on mη and dη in SingularGeometry, only the first is used.
Cutoffs need not converge at every point of the complement. -/
structure Absorption (μ : Measure Y) (s : ℝ)
    (R W : Type*) [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  jet : Y → Jet
  frame : ∀ y, Frame R W (jet y)
  pde : ∀ y, (jet y).residual = 0
  intRef : Integrable (fun y => (frame y).ref) μ
  chern : (∫ y, (frame y).ref ∂μ) = cw s
  A : Y → ℝ
  intA : Integrable (fun y => A y ^ 2) μ
  t : ℕ → ℝ
  tpos : ∀ n, 0 ≤ t n
  rate : Tendsto t atTop (𝓝 0)
  θ : ℕ → Y → ℝ
  cutoff : ∀ n y, (frame y).Cut (θ n y)
  range : ∀ n y, θ n y ∈ Set.Icc (0 : ℝ) 1
  bound : ∀ n y, Controlled (cutoff n y) (t n) (A y)
  compactStokes : ∀ n, ExactIntegral μ fun y => (square (cutoff n y)).exactCoeff

theorem Absorption.nonpos (S : Absorption μ s R W) : s ≤ 0 := by
  refine approximate (fun _ => S.intRef) (fun _ => S.chern) (fun _ => S.intA)
    ?_ S.tpos S.range S.bound S.compactStokes ?_ ?_
  · intro n
    simp [S.pde]
  · simp [S.pde]
  · have h := (((S.rate.pow 2).const_mul 4).add (S.rate.const_mul 2)).mul_const
      (∫ y, S.A y ^ 2 ∂μ)
    simpa using h

end Integral

/-- A stronger bound on the shrinking transition region. On a plateau
outside the compact core one still uses a vertical reference connection,
but no estimate on the lift is required. At points where dθ is nonzero,
the frame length times the coefficient of e ∧ dt is bounded below. -/
def Shell (C : L.Cut r) (t Z : ℝ) : Prop :=
  (r = 1 ∧ L.ev (L.D.d C.χ) = 0) ∨ ∃ A : Lift L,
    (L.ev (L.D.d C.χ) = 0 ∨
      (4 ≤ j.l ^ 2 * ‖A.pair‖ ^ 2 ∧ Nonempty (A.Control C t Z)))

theorem shell_pointwise {C : L.Cut r} (h : Shell C t Z)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    L.ref + (square C).exactCoeff ≤ (r * j.residual) ^ 2 + 5 * t ^ 2 * Z ^ 2 := by
  have hid := (square C).identity
  rw [square_flux, density_energy] at hid
  have hn := mul_nonneg (sq_nonneg r) j.torsion_nonneg
  have he := mul_nonneg (sq_nonneg r) (energy_nonneg j.H)
  have h0 : 0 ≤ 5 * t ^ 2 * Z ^ 2 := by positivity
  have plateau (hd : L.ev (L.D.d C.χ) = 0) : C.flux = 0 := by
    rw [Frame.Cut.flux, Frame.coeff, map_mul, hd, zero_mul, map_zero, Complex.zero_re]
  rcases h with ⟨rfl, hd⟩ | ⟨A, hA⟩
  · rw [plateau hd] at hid
    linarith only [hid, hn, he, h0]
  rw [A.ref_zero] at hid ⊢
  rcases hA with hd | ⟨hm, ⟨B⟩⟩
  · rw [plateau hd] at hid
    linarith only [hid, hn, he, h0]
  have hb := mul_le_mul_of_nonneg_left (Lift.flux_refined B ht)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
  have hs := sq_nonneg (r * Real.sqrt j.H.energy - 2 * t * Z)
  rw [sub_sq, mul_pow r, Real.sq_sqrt (energy_nonneg _)] at hs
  have ha := mul_le_mul_of_nonneg_left (A.mass hm) (sq_nonneg r)
  linarith only [hid, hb, hs, ha, sq_nonneg (r * ‖A.z‖ - t * Z)]

section ShellIntegral

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : ℝ}
    {J : Y → Jet} {F : ∀ y, Frame R W (J y)}
    {θ A : Y → ℝ} {C : ∀ y, (F y).Cut (θ y)}

/-- If A is supported only on the moving shell and t = O(1/R), the error
is O(1/R²) times the shell energy. Derivatives of η do not enter. -/
theorem shell_cut (ir : Integrable (fun y => (F y).ref) μ)
    (chern : (∫ y, (F y).ref ∂μ) = cw s)
    (ia : Integrable (fun y => A y ^ 2) μ)
    (ierr : Integrable (fun y => (θ y * (J y).residual) ^ 2) μ)
    (ht : 0 ≤ t) (hr : ∀ y, 0 ≤ θ y)
    (bound : ∀ y, Shell (C y) t (A y))
    (stokes : ExactIntegral μ fun y => (square (C y)).exactCoeff) :
    cw s ≤ (∫ y, (θ y * (J y).residual) ^ 2 ∂μ) +
      5 * t ^ 2 * ∫ y, A y ^ 2 ∂μ := by
  have h := integral_mono (ir.add stokes.integrable)
    (ierr.add (ia.const_mul (5 * t ^ 2))) (fun y => shell_pointwise (bound y) ht (hr y))
  simp only [Pi.add_apply] at h
  rw [integral_add ir stokes.integrable, stokes.zero, add_zero, chern,
      integral_add ierr (ia.const_mul _), integral_const_mul] at h
  exact h

/-- A subquadratic sequence of shell energies suffices. The metric and the
frames are allowed to vary with the cutoff. No global integrability of
weighted lift coefficients is assumed. -/
theorem shells_nonpos {J : ℕ → Y → Jet} {F : ∀ n y, Frame R W (J n y)}
    {θ A : ℕ → Y → ℝ} {C : ∀ n y, (F n y).Cut (θ n y)}
    {t : ℕ → ℝ}
    (ir : ∀ n, Integrable (fun y => (F n y).ref) μ)
    (chern : ∀ n, (∫ y, (F n y).ref ∂μ) = cw s)
    (ia : ∀ n, Integrable (fun y => A n y ^ 2) μ)
    (ierr : ∀ n, Integrable (fun y => (θ n y * (J n y).residual) ^ 2) μ)
    (ht : ∀ n, 0 ≤ t n) (hr : ∀ n y, 0 ≤ θ n y)
    (bound : ∀ n y, Shell (C n y) (t n) (A n y))
    (stokes : ∀ n, ExactIntegral μ fun y => (square (C n y)).exactCoeff)
    (err : Tendsto (fun n => ∫ y, (θ n y * (J n y).residual) ^ 2 ∂μ) atTop (𝓝 0))
    (cost : Tendsto (fun n => t n ^ 2 * ∫ y, A n y ^ 2 ∂μ) atTop (𝓝 0)) :
    s ≤ 0 := by
  apply nonpos_of_cw
  have h := ge_of_tendsto (err.add (cost.const_mul 5)) (Eventually.of_forall fun n => by
    simpa only [mul_assoc] using
      shell_cut (ir n) (chern n) (ia n) (ierr n) (ht n) (hr n) (bound n) (stokes n))
  simpa using h

end ShellIntegral
end Levi.Flux
