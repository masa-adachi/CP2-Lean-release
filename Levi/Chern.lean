import Levi.Forms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Integral inequalities, including the equality case

The measure space is the open complement, or the ambient space with its
measure restricted to the complement. These are conditional results.
The Chern–Weil normalization and the stated Stokes identities are inputs.
In the irregular case no separate integrability of the two singular terms
in the density is required. We work with real parts of four-form coefficients.
-/

noncomputable section
open MeasureTheory Filter Topology
open Levi.Forms

namespace Levi.Chern

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : ℝ}

def cw (s : ℝ) : ℝ := 4 * Real.pi ^ 2 * s

lemma nonpos_of_cw (h : cw s ≤ 0) : s ≤ 0 := by
  by_contra! hp
  exact not_lt.mpr h (show 0 < cw s by unfold cw; positivity)

/-! ## The two separate Stokes formulas in Parts III and IV -/

/-- Hypotheses on one metric, before the scalar equation is approximated.
They do not assume a trace sign or a residual bound. -/
structure SmoothStokes (μ : Measure Y) (s : ℝ) (J : Y → Jet) : Prop where
  p2 : Integrable (fun y => (J y).P.wedge (J y).P) μ
  dd : Integrable (fun y => (J y).ddPsi) μ
  chern : (∫ y, (J y).P.wedge (J y).P ∂μ) = cw s
  stokes : (∫ y, (J y).ddPsi ∂μ) = 0

theorem half_energy {J : Y → Jet} (h : SmoothStokes μ s J)
    (hi : Integrable (fun y => (J y).residual^2) μ) :
    cw s ≤ (∫ y, (J y).residual^2 ∂μ) / 2 := by
  have hd : Integrable (fun y => (J y).density) μ := h.p2.sub (h.dd.const_mul 2)
  calc
    cw s = ∫ y, (J y).density ∂μ := by
      unfold Jet.density
      rw [integral_sub h.p2 (h.dd.const_mul 2), integral_const_mul, h.stokes, h.chern]
      ring
    _ ≤ ∫ y, (J y).residual^2 / 2 ∂μ :=
      integral_mono hd (hi.div_const 2) (fun y => (J y).upper)
    _ = _ := integral_div 2 _

theorem nonpos_by_approximation {J : ℕ → Y → Jet}
    (h : ∀ n, SmoothStokes μ s (J n))
    (hi : ∀ n, Integrable (fun y => (J n y).residual^2) μ)
    (hlim : Tendsto (fun n => ∫ y, (J n y).residual^2 ∂μ) atTop (𝓝 0)) : s ≤ 0 := by
  apply nonpos_of_cw
  have bound := ge_of_tendsto (hlim.div_const 2)
    (Eventually.of_forall fun n => half_energy (h n) (hi n))
  simpa using bound

/-! ## Combined transgression for a general compact saturated set (Part V)

A stands for a constant times m |η| and D for a constant times |dη|.
Compact-core integrable errors can be absorbed in either envelope.
The coefficient t n can be any nonnegative sequence tending to zero.
Only the cut-off Stokes relation is assumed, never its limit.
-/

structure Singular (μ : Measure Y) (s : ℝ) where
  J : Y → Jet
  A : Y → ℝ
  D : Y → ℝ
  ref : Y → ℝ
  χ : ℕ → Y → ℝ
  flux : ℕ → Y → ℝ
  t : ℕ → ℝ
  frame : ∀ y, (J y).l ≠ 0
  pde : ∀ y, (J y).residual = 0
  leaf : ∀ y, (J y).H.row ≤ D y ^ 2
  deriv : ∀ y, (J y).torsion ≤ A y ^ 2
  intA : Integrable (fun y => A y ^ 2) μ
  intD : Integrable (fun y => D y ^ 2) μ
  meas : AEStronglyMeasurable (fun y => (J y).density) μ
  intRef : Integrable ref μ
  chern : (∫ y, ref y ∂μ) = cw s
  cutMeas : ∀ n, AEStronglyMeasurable (χ n) μ
  cut : ∀ n y, χ n y ∈ Set.Icc (0 : ℝ) 1
  cutLim : ∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1)
  rate : Tendsto t atTop (𝓝 0)
  tpos : ∀ n, 0 ≤ t n
  fluxMeas : ∀ n, AEStronglyMeasurable (flux n) μ
  fluxBound : ∀ n y, |flux n y| ≤ t n * (|A y| * |D y|)
  stokes : ∀ n, (∫ y, χ n y * ref y ∂μ) =
    (∫ y, χ n y * (J y).density ∂μ) + ∫ y, flux n y ∂μ

namespace Singular

variable (S : Singular μ s)

theorem density_integrable : Integrable (fun y => (S.J y).density) μ := by
  refine ((S.intD.const_mul 2).add S.intA).mono' S.meas ?_
  apply Eventually.of_forall
  intro y
  have ht := (S.J y).trace_H.trans (S.pde y)
  have hn := (S.J y).sign (S.pde y)
  rw [Real.norm_eq_abs, abs_of_nonpos hn, Jet.subtract_square, Herm.primitive_square ht]
  change _ ≤ 2 * S.D y ^ 2 + S.A y ^ 2
  linarith [Herm.primitive_bound ht (S.leaf y), S.deriv y]

include S in
theorem cut_limit {f : Y → ℝ} (hi : Integrable f μ) :
    Tendsto (fun n => ∫ y, S.χ n y * f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => |f y|)
    (fun n => (S.cutMeas n).mul hi.aestronglyMeasurable) hi.abs ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.cut n y).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (S.cut n y).2
  · apply Eventually.of_forall
    intro y
    simpa using (S.cutLim y).mul_const (f y)

theorem flux_zero : Tendsto (fun n => ∫ y, S.flux n y ∂μ) atTop (𝓝 0) := by
  let e : Y → ℝ := fun y => (S.A y ^ 2 + S.D y ^ 2) / 2
  have ie : Integrable e μ := (S.intA.add S.intD).div_const 2
  have bound (n : ℕ) (y : Y) : ‖S.flux n y‖ ≤ S.t n * e y := by
    rw [Real.norm_eq_abs]
    refine (S.fluxBound n y).trans (mul_le_mul_of_nonneg_left ?_ (S.tpos n))
    unfold e
    nlinarith [sq_nonneg (|S.A y| - |S.D y|), sq_abs (S.A y), sq_abs (S.D y)]
  have lim : Tendsto (fun n => S.t n * ∫ y, e y ∂μ) atTop (𝓝 0) := by
    simpa using S.rate.mul_const (∫ y, e y ∂μ)
  apply squeeze_zero_norm (fun n => ?_) lim
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (ie.const_mul _) (Eventually.of_forall (bound n))

theorem integral_formula : cw s = ∫ y, (S.J y).density ∂μ := by
  rw [← S.chern]
  have L := S.cut_limit S.intRef
  have R := (S.cut_limit S.density_integrable).add S.flux_zero
  rw [add_zero] at R
  apply tendsto_nhds_unique L
  exact R.congr' (Eventually.of_forall fun n => (S.stokes n).symm)

include S in
theorem nonpos : s ≤ 0 := by
  apply nonpos_of_cw
  rw [S.integral_formula]
  exact integral_nonpos (fun y => (S.J y).sign (S.pde y))

theorem rigidity (hz : s = 0) :
    ∀ᵐ y ∂μ, (S.J y).P = (S.J y).psi ∧ (S.J y).u = 0 ∧ (S.J y).v = 0 := by
  have he : (∫ y, -(S.J y).density ∂μ) = 0 := by
    rw [integral_neg, ← S.integral_formula, hz, cw]
    ring
  have ha : ∀ᵐ y ∂μ, 0 ≤ -(S.J y).density :=
    Eventually.of_forall fun y => neg_nonneg.mpr ((S.J y).sign (S.pde y))
  have hz' := (integral_eq_zero_iff_of_nonneg_ae ha S.density_integrable.neg).mp he
  filter_upwards [hz'] with y hy
  exact ((S.J y).equality_iff (S.pde y) (S.frame y)).mp (neg_eq_zero.mp hy)

end Singular
end Levi.Chern
