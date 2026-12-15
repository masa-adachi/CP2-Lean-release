import Levi.Transgression
import Levi.Chern

/-!
# Integrating the local formulas

This file passes from the exterior algebra calculation to scalar integrals
on a measure space. The normalization of the smooth reference curvature and
the vanishing integrals of the indicated exact forms are geometric inputs.
No Stokes statement for arbitrary singular primitives is used. In the
singular-set case only the *combined* primitive multiplied by a cutoff
has a prescribed zero integral of its derivative.

A choice of local frames and algebras may depend on the point. The `R`-forms
are germs on a chart and the `W`-forms are their values at the point. The
proof only requires the specified differential algebra and evaluation laws.
-/

noncomputable section
open MeasureTheory Filter Topology
open Levi.Forms Levi.Chern Levi.Transgression
open Levi.Transgression.Calculus

namespace Levi.Integration

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : ℝ}
variable {R W : Type*} [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

/-- A real coefficient of an exact four-form is integrable and integrates
to zero. Explicit integrability is important, since the Bochner integral in
Lean would also return zero on a nonintegrable function. -/
structure ExactIntegral (μ : Measure Y) (a : Y → ℝ) : Prop where
  integrable : Integrable a μ
  zero : (∫ y, a y ∂μ) = 0

/-- Local coframe, potential, squared frame length, holomorphic covector,
conjugate and evaluation. The auxiliary reference connection is `B`.
The leafwise part `η` may be set to zero for the two smooth formulas. -/
structure Frame (R W : Type*) [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]
    (j : Jet) where
  D : Calculus R
  G : Calculus W
  F : G.Coframe
  ev : R →ₐ[ℂ] W
  rep : W →ₗ[ℂ] ℂ
  volume : rep F.vol = 1
  f : R
  h : R
  b : R
  c : R
  B : R
  η : R
  hf : D.s f = f
  hh : D.s h = h
  hb : D.s b = -b
  hc : D.s c = -c
  he : D.s η = -η
  hph : D.p h = D.p f * h
  hqh : D.q h = D.q f * h
  hqb : D.q b = 0
  hpc : D.p c = 0
  E : D.AtPoint F ev j f h b c

namespace Frame

variable {j : Jet} (L : Frame R W j)

/-- Real coefficient in the chosen positive volume. -/
def coeff (a : R) := (L.rep (L.ev a)).re

theorem read {a : R} {r : ℝ} (ha : L.ev a = (r : ℂ) • L.F.vol) :
    L.coeff a = r := by
  rw [coeff, ha, map_smul, L.volume, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- The reference coefficient can be nonzero away from the deleted set. -/
def ref := L.coeff (L.D.P L.B ^ 2)

/-- Derivative of the ordinary connection transgression. -/
def first := L.coeff (L.D.d (L.D.cs (L.D.p L.f) L.B))

/-- Derivative of the second primitive `i bar∂ Ψ`. -/
def second := L.coeff (L.D.d (Complex.I • L.D.q (Psi L.h L.b L.c)))

theorem first_identity : j.P.wedge j.P = L.ref + L.first := by
  have hp : L.D.s (L.D.p L.f) = -L.D.p L.f := by rw [L.D.sp, L.hf]
  have he := L.read L.E.square
  rw [ref, first, L.D.d_cs hp, ← he]
  simp only [coeff, map_sub, Complex.sub_re]
  ring

theorem second_identity : j.ddPsi = L.second :=
  (L.read (L.E.second_stokes L.hf L.hh L.hb L.hph L.hqh L.hqb L.hpc)).symm

/-- Combined primitive used only on the complement. -/
def xi := L.D.Xi (L.D.p L.f) L.η L.B (Psi L.h L.b L.c)

/-- A germ of a cutoff with prescribed value. -/
structure Cut (r : ℝ) where
  χ : R
  even : L.D.s χ = χ
  value : L.ev χ = algebraMap ℂ W (r : ℂ)

namespace Cut

variable {L : Frame R W j} {r : ℝ} (C : L.Cut r)

def flux := L.coeff (L.D.d C.χ * L.xi)

def exactCoeff := L.coeff (L.D.d (C.χ * L.xi))

theorem identity : r * L.ref = r * j.density + C.flux - C.exactCoeff :=
  L.E.cutoff L.hf L.hh L.hb L.hc L.he L.hph L.hqh L.hqb L.hpc
    L.rep L.volume r C.even C.value

end Cut
end Frame

variable {J : Y → Jet}

/-- Two applications of compact Stokes, together with Chern–Weil for the
reference connection, suffice for the smooth integral hypotheses. -/
theorem smooth_stokes (L : ∀ y, Frame R W (J y))
    (iRef : Integrable (fun y => (L y).ref) μ)
    (normRef : (∫ y, (L y).ref ∂μ) = cw s)
    (h₁ : ExactIntegral μ fun y => (L y).first)
    (h₂ : ExactIntegral μ fun y => (L y).second) :
    SmoothStokes μ s J := by
  have hP : (fun y => (J y).P.wedge (J y).P) =
      fun y => (L y).ref + (L y).first := funext fun y => (L y).first_identity
  have hDD : (fun y => (J y).ddPsi) =
      fun y => (L y).second := funext fun y => (L y).second_identity
  constructor
  · rw [hP]; exact iRef.add h₁.integrable
  · rw [hDD]; exact h₂.integrable
  · rw [hP, integral_add iRef h₁.integrable, normRef, h₁.zero, add_zero]
  · rw [hDD]; exact h₂.zero

/-- Smooth approximation with the connection forms evaluated in local
frames. The two scalar Stokes identities for the jet are proved above. -/
theorem smooth_nonpos {K : ℕ → Y → Jet}
    (L : ∀ n y, Frame R W (K n y))
    (iRef : ∀ n, Integrable (fun y => (L n y).ref) μ)
    (normRef : ∀ n, (∫ y, (L n y).ref ∂μ) = cw s)
    (h₁ : ∀ n, ExactIntegral μ fun y => (L n y).first)
    (h₂ : ∀ n, ExactIntegral μ fun y => (L n y).second)
    (hi : ∀ n, Integrable (fun y => (K n y).residual^2) μ)
    (hlim : Tendsto (fun n => ∫ y, (K n y).residual^2 ∂μ) atTop (𝓝 0)) :
    s ≤ 0 :=
  nonpos_by_approximation
    (fun n => smooth_stokes (L n) (iRef n) (normRef n) (h₁ n) (h₂ n)) hi hlim

/-- For a single cutoff, the reference term and the flux are integrable.
The cut-off density is then integrable by subtraction from the exact form.
The singular terms entering the density are never integrated separately. -/
theorem cutoff_stokes {L : ∀ y, Frame R W (J y)} {χ : Y → ℝ}
    (C : ∀ y, (L y).Cut (χ y))
    (iRef : Integrable (fun y => χ y * (L y).ref) μ)
    (iFlux : Integrable (fun y => (C y).flux) μ)
    (h : ExactIntegral μ fun y => (C y).exactCoeff) :
    (∫ y, χ y * (L y).ref ∂μ) =
      (∫ y, χ y * (J y).density ∂μ) + ∫ y, (C y).flux ∂μ := by
  have he : (fun y => χ y * (J y).density) =
      fun y => χ y * (L y).ref + (C y).exactCoeff - (C y).flux := by
    funext y
    rw [(C y).identity]
    ring
  have iadd : Integrable (fun y => χ y * (L y).ref + (C y).exactCoeff) μ :=
    iRef.add h.integrable
  rw [he, integral_sub iadd iFlux, integral_add iRef h.integrable,
    h.zero]
  ring

/-- Input for a singular set. `A` and `D` are the two energy envelopes, not
the differential or the connection. Apart from the frame laws, only
pointwise bounds, integrability, Chern–Weil for the smooth connection,
the scalar equation, cutoff convergence and compact-support Stokes for
`d(χ Ξ)` are assumed. In particular no equation between the three integrals
of reference, density and flux appears among these fields. -/
structure SingularGeometry (μ : Measure Y) (s : ℝ)
    (R W : Type*) [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  jet : Y → Jet
  localFrame : ∀ y, Frame R W (jet y)
  χ : ℕ → Y → ℝ
  cutoff : ∀ n y, (localFrame y).Cut (χ n y)
  A : Y → ℝ
  D : Y → ℝ
  t : ℕ → ℝ
  frame : ∀ y, (jet y).l ≠ 0
  pde : ∀ y, (jet y).residual = 0
  leaf : ∀ y, (jet y).H.row ≤ D y ^ 2
  deriv : ∀ y, (jet y).torsion ≤ A y ^ 2
  intA : Integrable (fun y => A y ^ 2) μ
  intD : Integrable (fun y => D y ^ 2) μ
  meas : AEStronglyMeasurable (fun y => (jet y).density) μ
  intRef : Integrable (fun y => (localFrame y).ref) μ
  chern : (∫ y, (localFrame y).ref ∂μ) = cw s
  cutMeas : ∀ n, AEStronglyMeasurable (χ n) μ
  cut : ∀ n y, χ n y ∈ Set.Icc (0 : ℝ) 1
  cutLim : ∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1)
  rate : Tendsto t atTop (𝓝 0)
  tpos : ∀ n, 0 ≤ t n
  fluxMeas : ∀ n, AEStronglyMeasurable (fun y => (cutoff n y).flux) μ
  fluxBound : ∀ n y, |(cutoff n y).flux| ≤ t n * (|A y| * |D y|)
  compactStokes : ∀ n, ExactIntegral μ fun y => (cutoff n y).exactCoeff

namespace SingularGeometry

variable (S : SingularGeometry μ s R W)

theorem integrable_weighted_ref (n : ℕ) :
    Integrable (fun y => S.χ n y * (S.localFrame y).ref) μ := by
  refine S.intRef.abs.mono' ((S.cutMeas n).mul S.intRef.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.cut n y).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (S.cut n y).2

theorem integrable_flux (n : ℕ) :
    Integrable (fun y => (S.cutoff n y).flux) μ := by
  have hi : Integrable (fun y => S.t n * ((S.A y ^ 2 + S.D y ^ 2) / 2)) μ :=
    ((S.intA.add S.intD).div_const 2).const_mul _
  refine hi.mono' (S.fluxMeas n) ?_
  apply Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs]
  refine (S.fluxBound n y).trans (mul_le_mul_of_nonneg_left ?_ (S.tpos n))
  nlinarith [sq_nonneg (|S.A y| - |S.D y|), sq_abs (S.A y), sq_abs (S.D y)]

/-- The scalar relation in `Chern.Singular.stokes` follows from the local
combined transgression, the product rule and compact-support Stokes. -/
theorem stokes (n : ℕ) :
    (∫ y, S.χ n y * (S.localFrame y).ref ∂μ) =
      (∫ y, S.χ n y * (S.jet y).density ∂μ) + ∫ y, (S.cutoff n y).flux ∂μ :=
  cutoff_stokes (S.cutoff n) (S.integrable_weighted_ref n)
    (S.integrable_flux n) (S.compactStokes n)

/-- Feed the geometric inputs to the limit argument without adding a
hypothesis for the scalar cut-off identity. -/
def toSingular : Singular μ s where
  J := S.jet
  A := S.A
  D := S.D
  ref := fun y => (S.localFrame y).ref
  χ := S.χ
  flux := fun n y => (S.cutoff n y).flux
  t := S.t
  frame := S.frame
  pde := S.pde
  leaf := S.leaf
  deriv := S.deriv
  intA := S.intA
  intD := S.intD
  meas := S.meas
  intRef := S.intRef
  chern := S.chern
  cutMeas := S.cutMeas
  cut := S.cut
  cutLim := S.cutLim
  rate := S.rate
  tpos := S.tpos
  fluxMeas := S.fluxMeas
  fluxBound := S.fluxBound
  stokes := S.stokes

include S in
theorem nonpos : s ≤ 0 := S.toSingular.nonpos

theorem rigidity (hz : s = 0) :
    ∀ᵐ y ∂μ, (S.jet y).P = (S.jet y).psi ∧ (S.jet y).u = 0 ∧ (S.jet y).v = 0 :=
  S.toSingular.rigidity hz

end SingularGeometry
end Levi.Integration
