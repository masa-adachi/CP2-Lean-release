import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The pointwise part of the two Chern number arguments

We store the Hermitian coefficients in a *unitary* coframe. The off-diagonal
entry of the first row is x + i y. Products in degree four are their scalar
coefficients relative to ω²/2. The input of the computation is a pointwise
two-jet, not a hypothesis about the sign of a form.
-/

noncomputable section

namespace Levi.Forms

@[ext] structure Herm where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

namespace Herm

def trace (h : Herm) := h.a + h.b
def wedge (h k : Herm) := h.a * k.b + h.b * k.a - 2*(h.x*k.x + h.y*k.y)
def diff (h k : Herm) : Herm := ⟨h.a-k.a, h.b-k.b, h.x-k.x, h.y-k.y⟩
def energy (h : Herm) := h.a^2 + h.b^2 + 2*(h.x^2 + h.y^2)
def row (h : Herm) := h.a^2 + h.x^2 + h.y^2
def primitiveError (h : Herm) := (h.a-h.b)^2/2 + 2*(h.x^2 + h.y^2)

theorem primitiveError_nonneg (h : Herm) : 0 ≤ h.primitiveError := by
  unfold primitiveError
  positivity

theorem square_formula (h : Herm) :
    h.wedge h = h.trace^2 / 2 - h.primitiveError := by
  unfold wedge trace primitiveError
  ring

theorem primitive_square {h : Herm} (ht : h.trace = 0) :
    h.wedge h = -h.energy := by
  unfold wedge energy
  unfold trace at ht
  rw [show h.b = -h.a by linarith]
  ring

/-- In the singular-set argument only the tangential row is estimated directly. -/
theorem energy_eq_twice_row {h : Herm} (ht : h.trace = 0) :
    h.energy = 2 * h.row := by
  unfold trace at ht
  unfold row energy
  rw [show h.b = -h.a by linarith]
  ring

theorem primitive_bound {h : Herm} {d : ℝ} (ht : h.trace = 0) (hr : h.row ≤ d^2) :
    h.energy ≤ 2 * d^2 := by rw [energy_eq_twice_row ht]; linarith

theorem wedge_diff (p s : Herm) :
    (p.diff s).wedge (p.diff s) = p.wedge p - 2*p.wedge s + s.wedge s := by
  simp only [wedge, diff]
  ring

end Herm

/-- A complex covector (u + iv, w + iz). -/
structure Covector where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ

def Covector.mass (c : Covector) := c.u^2 + c.v^2 + c.w^2 + c.z^2

/-- Hermitian coefficients of (i/2) s β ∧ β̅, with s the squared frame length. -/
def Covector.psi (c : Covector) (s : ℝ) : Herm :=
  ⟨s*(c.u^2 + c.v^2), s*(c.w^2 + c.z^2),
   s*(c.u*c.w + c.v*c.z), s*(c.v*c.w - c.u*c.z)⟩

theorem Covector.psi_square (c : Covector) (s : ℝ) :
    (c.psi s).wedge (c.psi s) = 0 := by simp only [Herm.wedge, psi]; ring

theorem Covector.psi_trace (c : Covector) (s : ℝ) :
    (c.psi s).trace = s * c.mass := by simp only [Herm.trace, psi, mass]; ring

/-- s is stored as l². u+iv is the coefficient of D'β in dz₁ ∧ dz₂. -/
structure Jet where
  P : Herm
  β : Covector
  l : ℝ
  u : ℝ
  v : ℝ

namespace Jet

def psi (j : Jet) := j.β.psi (j.l^2)
def H (j : Jet) := j.P.diff j.psi
def residual (j : Jet) := j.P.trace - j.l^2 * j.β.mass
def torsion (j : Jet) := 4 * j.l^2 * (j.u^2 + j.v^2)
/-- Local formula for i ∂∂̄ Ψ from the product rule, not an integral. -/
def ddPsi (j : Jet) := j.P.wedge j.psi + j.torsion / 2
def density (j : Jet) := j.P.wedge j.P - 2 * j.ddPsi

theorem trace_H (j : Jet) : j.H.trace = j.residual := by
  change j.P.a - j.psi.a + (j.P.b - j.psi.b) = _
  have hp : j.psi.a + j.psi.b = j.l^2 * j.β.mass := j.β.psi_trace _
  unfold residual Herm.trace
  linarith

theorem torsion_nonneg (j : Jet) : 0 ≤ j.torsion := by unfold torsion; positivity

theorem subtract_square (j : Jet) : j.density = j.H.wedge j.H - j.torsion := by
  have hz : j.psi.wedge j.psi = 0 := j.β.psi_square _
  unfold H density ddPsi
  rw [Herm.wedge_diff, hz]
  ring

/-- Parts III–IV: equality with both remainder terms retained. -/
theorem exact_gap (j : Jet) :
    j.density + j.H.primitiveError + j.torsion = j.residual^2 / 2 := by
  rw [subtract_square, Herm.square_formula, trace_H]
  ring

theorem upper (j : Jet) : j.density ≤ j.residual^2 / 2 := by
  linarith [j.exact_gap, j.torsion_nonneg, j.H.primitiveError_nonneg]

/-- Part V (13), also valid where β vanishes. -/
theorem sign (j : Jet) (h : j.residual = 0) : j.density ≤ 0 := by
  have u := j.upper
  rw [h] at u
  norm_num at u
  exact u

theorem equality_iff (j : Jet) (h : j.residual = 0) (hl : j.l ≠ 0) :
    j.density = 0 ↔ j.P = j.psi ∧ j.u = 0 ∧ j.v = 0 := by
  rw [subtract_square, Herm.primitive_square (j.trace_H.trans h)]
  constructor
  · intro eq
    have he : 0 ≤ j.H.energy := by unfold Herm.energy; positivity
    have hz : j.H.energy = 0 := by linarith [j.torsion_nonneg]
    have hu : j.torsion = 0 := by linarith
    have hv : j.u^2 + j.v^2 = 0 :=
      (mul_eq_zero.mp hu).resolve_left (by positivity)
    have h1 : j.H.a = 0 := by
      unfold Herm.energy at hz
      nlinarith [sq_nonneg j.H.b, sq_nonneg j.H.x, sq_nonneg j.H.y]
    have h2 : j.H.b = 0 := by
      unfold Herm.energy at hz
      nlinarith [sq_nonneg j.H.a, sq_nonneg j.H.x, sq_nonneg j.H.y]
    have h3 : j.H.x = 0 := by
      unfold Herm.energy at hz
      nlinarith [sq_nonneg j.H.a, sq_nonneg j.H.b, sq_nonneg j.H.y]
    have h4 : j.H.y = 0 := by
      unfold Herm.energy at hz
      nlinarith [sq_nonneg j.H.a, sq_nonneg j.H.b, sq_nonneg j.H.x]
    exact ⟨Herm.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2) (sub_eq_zero.mp h3)
      (sub_eq_zero.mp h4), by nlinarith [sq_nonneg j.v], by nlinarith [sq_nonneg j.u]⟩
  · rintro ⟨eq, hu, hv⟩
    simp [H, Herm.diff, Herm.energy, torsion, eq, hu, hv]

end Jet
end Levi.Forms
