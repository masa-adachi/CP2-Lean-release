import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variation of the cone metric along the pencil

Sections 4–5 of *Hyperbolic cone metrics and the Baum–Bott sum on a
pencil of lines*. The coefficients in (7) are evaluated along actual
holomorphically moving simple roots. Their antiholomorphic derivatives
are computed from the real Fréchet derivative. The cone equation makes
the term from the motion of each root vanish, giving (8).
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex
open scoped ComplexConjugate

/-- The antiholomorphic Wirtinger derivative. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- The holomorphic Wirtinger derivative, also for nonholomorphic functions. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

variable {z : ℂ} {f g : ℂ → ℂ}

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  unfold dbar
  rw [h.fderiv_eq]

theorem dz_congr (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  unfold dz
  rw [h.fderiv_eq]

theorem dbar_hol (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  have h (a : ℂ) : fderiv ℝ f z a = a * deriv f z :=
    DFunLike.congr_fun (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv a
  rw [dbar, h, h, ← mul_assoc I, I_mul_I]
  ring

theorem dz_hol (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  have h (a : ℂ) : fderiv ℝ f z a = a * deriv f z :=
    DFunLike.congr_fun (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv a
  rw [dz, h, h, ← mul_assoc I, I_mul_I]
  ring

theorem dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun t => f t * g t) z = f z * dbar g z + g z * dbar f z := by
  simp only [dbar, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun t => f t + g t) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_add hf hg, ContinuousLinearMap.add_apply]
  ring

theorem dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun t => f t - g t) z = dbar f z - dbar g z := by
  simp only [dbar, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]
  ring

theorem dbar_div_hol (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z)
    (hn : g z ≠ 0) :
    dbar (fun t => f t / g t) z = dbar f z / g z := by
  simp only [div_eq_mul_inv, dbar_mul hf ((hg.inv hn).restrictScalars ℝ),
    dbar_hol (hg.inv hn)]
  ring

theorem dbar_sum {ι : Type*} [Fintype ι] (a : ι → ℂ → ℂ)
    (h : ∀ j, DifferentiableAt ℝ (a j) z) :
    dbar (fun t => ∑ j, a j t) z = ∑ j, dbar (a j) z := by
  simp only [dbar, fderiv_sum (u := Finset.univ) (fun j _ => h j),
    ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]

theorem dbar_linear (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + I * L (I * a) = conj a * (L 1 + I * L I) := by
  have h (v : ℂ) : L v = v.re * L 1 + v.im * L I := by
    have he : v = v.re • (1 : ℂ) + v.im • I := by simp [real_smul]
    calc
      L v = L (v.re • (1 : ℂ) + v.im • I) := congrArg L he
      _ = _ := by rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have hc : conj a = a.re - a.im * I := by
    simpa [sub_eq_add_neg] using (re_add_im (conj a)).symm
  rw [h a, h (I * a), hc, I_mul_re, I_mul_im, ofReal_neg]
  ring_nf
  simp [I_sq]
  ring

/-- Chain rule along a holomorphic graph. -/
theorem dbar_graph {W : ℂ × ℂ → ℂ} {s : ℂ → ℂ}
    (hW : DifferentiableAt ℝ W (z, s z)) (hs : DifferentiableAt ℂ s z) :
    dbar (fun t => W (t, s t)) z = dbar (fun t => W (t, s z)) z +
      conj (deriv s z) * dbar (fun w => W (z, w)) (s z) := by
  let L := fderiv ℝ W (z, s z)
  let M := L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have hd (a : ℂ) : fderiv ℝ (fun t => W (t, s t)) z a =
      fderiv ℝ (fun t => W (t, s z)) z a + M (a * deriv s z) := by
    have h₁ := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk
      (hs.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (s z) z)
    have he : L (a, a * deriv s z) = L (a,0) + L (0,a * deriv s z) := by
      rw [← map_add]
      simp
    exact (DFunLike.congr_fun (hW.hasFDerivAt.comp z h₁).fderiv a).trans
      (he.trans (congrArg (· + M (a * deriv s z))
        (DFunLike.congr_fun (hW.hasFDerivAt.comp z h₂).fderiv a).symm))
  have hw (a : ℂ) : fderiv ℝ (fun w => W (z,w)) (s z) a = M a :=
    DFunLike.congr_fun (hW.hasFDerivAt.comp (s z)
      ((hasFDerivAt_const (𝕜 := ℝ) z (s z)).prodMk (hasFDerivAt_id (s z)))).fderiv a
  unfold dbar
  rw [hd, hd, one_mul, hw, hw, ← mul_div_assoc, ← dbar_linear]
  ring

/-- Differentiate (7), treating its three holomorphic factors separately. -/
theorem dbar_coeff {Q S Pw W : ℂ → ℂ}
    (hQ : DifferentiableAt ℂ Q z) (hS : DifferentiableAt ℂ S z)
    (hP : DifferentiableAt ℂ Pw z) (hW : DifferentiableAt ℝ W z) (hn : Pw z ≠ 0) :
    dbar (fun t => (2 * Q t * W t ^ 2 - 2 * S t * W t) / Pw t) z =
      4 * ((Q z * W z - S z / 2) / Pw z) * dbar W z := by
  have hq := hQ.const_mul 2
  have hs := hS.const_mul 2
  have hq' := hq.restrictScalars ℝ
  have hs' := hs.restrictScalars ℝ
  simp only [pow_two]
  rw [dbar_div_hol ((hq'.mul (hW.mul hW)).sub (hs'.mul hW)) hP hn,
    dbar_sub (hq'.mul (hW.mul hW)) (hs'.mul hW),
    dbar_mul hq' (hW.mul hW), dbar_mul hs' hW, dbar_mul hW hW, dbar_hol hq, dbar_hol hs]
  ring

/-- Local form and log density with one simple zero selected. -/
structure MovingRoot where
  P : ℂ × ℂ → ℂ
  Q : ℂ × ℂ → ℂ
  U : ℂ × ℂ → ℝ
  s : ℂ → ℂ

namespace MovingRoot
variable (p : MovingRoot)

def graph (t : ℂ) := (t, p.s t)

def Pw (x : ℂ × ℂ) := deriv (fun w => p.P (x.1,w)) x.2

def S (x : ℂ × ℂ) :=
  deriv (fun t => p.P (t,x.2)) x.1 - deriv (fun w => p.Q (x.1,w)) x.2

def W (x : ℂ × ℂ) := dz (fun w => p.U (x.1,w)) x.2

def B (t : ℂ) : ℂ :=
  (2 * p.Q (p.graph t) * p.W (p.graph t) ^ 2 -
    2 * p.S (p.graph t) * p.W (p.graph t)) / p.Pw (p.graph t)

def d (t : ℂ) : ℂ :=
  (p.Q (p.graph t) * p.W (p.graph t) - p.S (p.graph t) / 2) / p.Pw (p.graph t)

/-- Conjugate mixed derivative, written using the derivative of U_w. -/
def c (t : ℂ) : ℂ := conj (dbar (fun b => p.W (b,p.s t)) t)

/-- The first-order hypotheses for differentiation at a given parameter.
The equation here is (3) on the graph, with all zeros removed from U. -/
structure Regular (t : ℂ) : Prop where
  hol : DifferentiableAt ℂ p.s t
  root : p.P (p.graph t) = 0
  simple : p.Pw (p.graph t) ≠ 0
  hQ : DifferentiableAt ℂ p.Q (p.graph t)
  hS : DifferentiableAt ℂ p.S (p.graph t)
  hPw : DifferentiableAt ℂ p.Pw (p.graph t)
  hW : DifferentiableAt ℝ p.W (p.graph t)
  cone : dbar (fun w => p.W (t,w)) (p.s t) =
    ↑(‖p.P (p.graph t)‖ ^ 2 * Real.exp (2 * p.U (p.graph t)))

variable {p}

theorem Regular.graph (h : p.Regular z) : DifferentiableAt ℂ p.graph z :=
  differentiableAt_id.prodMk h.hol

theorem Regular.derivative (h : p.Regular z) :
    DifferentiableAt ℝ p.B z ∧ dbar p.B z = 4 * p.d z * conj (p.c z) := by
  have hQ := h.hQ.comp z h.graph
  have hS := h.hS.comp z h.graph
  have hP := h.hPw.comp z h.graph
  have hW := h.hW.comp z (h.graph.restrictScalars ℝ)
  constructor
  · have hnum := (((hQ.restrictScalars ℝ).const_mul 2).mul (hW.pow 2)).sub
      (((hS.restrictScalars ℝ).const_mul 2).mul hW)
    simpa only [B, div_eq_mul_inv, Function.comp_def] using
      hnum.mul ((hP.inv h.simple).restrictScalars ℝ)
  · have hw : dbar (p.W ∘ p.graph) z = conj (p.c z) := by
      change dbar (fun t => p.W (t,p.s t)) z = _
      rw [dbar_graph h.hW h.hol, h.cone, h.root]
      simp [c]
    exact (dbar_coeff hQ hS hP hW h.simple).trans (congrArg (4 * p.d z * ·) hw)

end MovingRoot

/-- Formula (8) on a chamber. No labeling of roots outside the chamber
is required, and positivity will apply to the whole sum. -/
theorem moving_sum {ι : Type*} [Fintype ι] (R : ι → MovingRoot)
    (h : ∀ j, (R j).Regular z) :
    DifferentiableAt ℝ (fun t => ∑ j, (R j).B t) z ∧
      dbar (fun t => ∑ j, (R j).B t) z = 4 * ∑ j, (R j).d z * conj ((R j).c z) := by
  constructor
  · exact (HasFDerivAt.sum (u := Finset.univ)
      (fun j _ => (h j).derivative.1.hasFDerivAt)).differentiableAt
  · rw [dbar_sum (fun j => (R j).B) (fun j => (h j).derivative.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => ((h j).derivative.2.trans (by ring))

theorem dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun t => f t * g t) z = f z * dz g z + g z * dz f z := by
  simp only [dz, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun t => f t - g t) z = dz f z - dz g z := by
  simp only [dz, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]
  ring

theorem dbar_conj (hf : DifferentiableAt ℝ f z) :
    dbar (fun t => conj (f t)) z = conj (dz f z) := by
  have h (v : ℂ) : fderiv ℝ (fun t => conj (f t)) z v = conj (fderiv ℝ f z v) :=
    DFunLike.congr_fun (conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v
  simp only [dbar, dz, h, map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  ring

theorem dz_conj (hf : DifferentiableAt ℝ f z) :
    dz (fun t => conj (f t)) z = conj (dbar f z) := by
  have h (v : ℂ) : fderiv ℝ (fun t => conj (f t)) z v = conj (fderiv ℝ f z v) :=
    DFunLike.congr_fun (conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v
  simp only [dbar, dz, h, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

/-- Differentiation of the exponential in (3). -/
theorem dz_exp_two (hf : DifferentiableAt ℝ f z) :
    dz (fun t => exp (2 * f t)) z = 2 * dz f z * exp (2 * f z) := by
  unfold dz
  rw [((hf.hasFDerivAt.const_mul 2).cexp).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Differentiating the right-hand side of the cone equation in either
coordinate. -/
theorem dz_source (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun t => f t * conj (f t) * exp (2 * g t)) z =
      (deriv f z + 2 * f z * dz g z) * conj (f z) * exp (2 * g z) := by
  have hf' := hf.restrictScalars ℝ
  have hc : DifferentiableAt ℝ (fun t => conj (f t)) z :=
    (conjCLE.hasFDerivAt.comp z hf'.hasFDerivAt).differentiableAt
  rw [dz_mul (hf'.mul hc) (hg.const_mul 2).cexp, dz_mul hf' hc,
    dz_conj hf', dbar_hol hf, dz_hol hf, dz_exp_two hg, map_zero]
  ring

/-- The derivative at fixed transverse coordinate in (4). The arguments
W and Z stand for U_w and U_z on the chosen fiber. -/
def variation (P Q S W Z : ℂ → ℂ) (w : ℂ) : ℂ :=
  Z w - Q w / P w * W w + S w / (2 * P w)

/-- The regularized antiholomorphic derivative, defined also at every root. -/
def regularBar (P Q U Z : ℂ → ℂ) (w : ℂ) : ℂ :=
  dbar Z w - Q w * conj (P w) * exp (2 * U w)

variable {P Q S W Z U : ℂ → ℂ} {w : ℂ}

/-- The first cancellation in (6). -/
theorem variation_dbar (hp : DifferentiableAt ℂ P w) (hq : DifferentiableAt ℂ Q w)
    (hs : DifferentiableAt ℂ S w) (hw : DifferentiableAt ℝ W w)
    (hz : DifferentiableAt ℝ Z w) (hn : P w ≠ 0)
    (he : dbar W w = P w * conj (P w) * exp (2 * U w)) :
    DifferentiableAt ℝ (variation P Q S W Z) w ∧
      dbar (variation P Q S W Z) w = regularBar P Q U Z w := by
  have hqp := hq.div hp hn
  have hsp := hs.div (hp.const_mul 2) (mul_ne_zero two_ne_zero hn)
  have hq' := hqp.restrictScalars ℝ
  have hs' := hsp.restrictScalars ℝ
  refine ⟨(hz.sub (hq'.mul hw)).add hs', ?_⟩
  unfold variation regularBar
  rw [dbar_add (hz.sub (hq'.mul hw)) hs', dbar_sub hz (hq'.mul hw),
    dbar_mul hq' hw, dbar_hol hqp, dbar_hol hsp, he]
  field_simp
  ring

/-- The second equation in (6). The differentiated source is the result
of interchanging the derivatives and applying `dz_source` in the base
coordinate, with P_z = S + Q_w. -/
theorem variation_eq (hp : DifferentiableAt ℂ P w) (hq : DifferentiableAt ℂ Q w)
    (hu : DifferentiableAt ℝ U w) (hb : DifferentiableAt ℝ (dbar Z) w)
    (hn : P w ≠ 0) (hW : dz U w = W w)
    (hsource : dz (dbar Z) w =
      (S w + deriv Q w + 2 * P w * Z w) * conj (P w) * exp (2 * U w)) :
    DifferentiableAt ℝ (regularBar P Q U Z) w ∧
      dz (regularBar P Q U Z) w =
        2 * (P w * conj (P w) * exp (2 * U w)) * variation P Q S W Z w := by
  have hp' := hp.restrictScalars ℝ
  have hc : DifferentiableAt ℝ (fun t => conj (P t)) w :=
    (conjCLE.hasFDerivAt.comp w hp'.hasFDerivAt).differentiableAt
  have hq' := hq.restrictScalars ℝ
  have he := (hu.const_mul 2).cexp
  refine ⟨hb.sub ((hq'.mul hc).mul he), ?_⟩
  unfold regularBar variation
  rw [dz_sub hb ((hq'.mul hc).mul he), dz_mul (hq'.mul hc) he, dz_mul hq' hc,
    dz_conj hp', dbar_hol hp, dz_hol hq, dz_exp_two hu, map_zero, hW, hsource]
  field_simp
  ring

/-- The energy density entering Green's identity in §5. -/
theorem flux_eq {r rbar : ℂ → ℂ} {ρ : ℝ}
    (hr : DifferentiableAt ℝ r w) (hb : DifferentiableAt ℝ rbar w)
    (h1 : dbar r w = rbar w) (h2 : dz rbar w = 2 * (ρ : ℂ)^2 * r w) :
    dbar (fun v => r v * conj (rbar v)) w = ↑(‖rbar w‖^2 + 2 * ρ^2 * ‖r w‖^2 : ℝ) := by
  have hc : DifferentiableAt ℝ (fun v => conj (rbar v)) w :=
    (conjCLE.hasFDerivAt.comp w hb.hasFDerivAt).differentiableAt
  rw [dbar_mul hr hc, dbar_conj hb, h1, h2]
  simp only [map_mul, map_pow, map_ofNat, conj_ofReal, ofReal_add,
    ofReal_mul, ofReal_ofNat, Complex.sq_norm, ← mul_conj, ofReal_pow]
  ring

/-- The sign of the principal part is negative in the vertical variable.
No distributional derivative across the root is involved. -/
theorem variation_pole (hp : DifferentiableAt ℂ P w) (h0 : P w = 0)
    (hn : deriv P w ≠ 0) (hq : ContinuousAt Q w) (hs : ContinuousAt S w)
    (hw : ContinuousAt W w) (hz : ContinuousAt Z w) :
    Tendsto (fun v => (v-w) * variation P Q S W Z v) (𝓝[≠] w)
      (𝓝 (-((Q w * W w - S w / 2) / deriv P w))) := by
  have hd := hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt
  have hZ : Tendsto (fun v => (v-w) * Z v) (𝓝[≠] w) (𝓝 0) := by
    simpa using ((continuousAt_id.sub continuousAt_const).mul hz :
      ContinuousAt (fun v => (v-w) * Z v) w).tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
  have hc := hZ.sub (((hq.mul hw).sub (hs.div_const 2)).continuousWithinAt.tendsto.div hd hn)
  rw [zero_sub] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hne : v - w ≠ 0 := sub_ne_zero.mpr hv
  simp only [Pi.div_apply, variation, slope_def_field, h0, sub_zero, div_div_eq_mul_div]
  by_cases he : P v = 0
  · simp [he]
  · field_simp
    ring


/-- The limiting value c_j of the smooth term in (6). -/
theorem regularBar_value (h0 : P w = 0) (hp : ContinuousAt P w)
    (hq : ContinuousAt Q w) (hu : ContinuousAt U w) (hz : ContinuousAt (dbar Z) w) :
    Tendsto (regularBar P Q U Z) (𝓝[≠] w) (𝓝 (dbar Z w)) := by
  have hc : ContinuousAt (regularBar P Q U Z) w :=
    hz.sub ((hq.mul (conjCLE.continuous.continuousAt.comp hp)).mul (hu.const_mul 2).cexp)
  have hv : regularBar P Q U Z w = dbar Z w := by simp [regularBar, h0]
  rw [← hv]
  exact hc.continuousWithinAt

/-- Numerator of the coefficient (7) before evaluation at a root. -/
def traceNumerator (Q S W : ℂ → ℂ) (w : ℂ) : ℂ :=
  2 * Q w * W w ^ 2 - 2 * S w * W w

/-- The integrand on the right of (11). -/
def traceSource (P Q S W U : ℂ → ℂ) (w : ℂ) : ℂ :=
  (4 * Q w * W w - 2 * S w) * conj (P w) * exp (2 * U w)

/-- Cancellation for the trace across collisions. The right-hand side
continues through multiple roots and does not divide by Q. -/
theorem trace_dbar (hp : DifferentiableAt ℂ P w) (hq : DifferentiableAt ℂ Q w)
    (hs : DifferentiableAt ℂ S w) (hw : DifferentiableAt ℝ W w)
    (hn : P w ≠ 0) (he : dbar W w = P w * conj (P w) * exp (2 * U w)) :
    dbar (fun v => traceNumerator Q S W v / P v) w = traceSource P Q S W U w := by
  unfold traceNumerator
  rw [dbar_coeff hq hs hp hw hn, he, traceSource]
  field_simp
  ring

/-- The trace of a cluster on the support of a cutoff, expressed via
smooth data wherever the cutoff derivative vanishes. -/
theorem trace_cutoff_dbar {χ : ℂ → ℂ} (hχ : DifferentiableAt ℝ χ w)
    (hp : DifferentiableAt ℂ P w) (hq : DifferentiableAt ℂ Q w)
    (hs : DifferentiableAt ℂ S w) (hw : DifferentiableAt ℝ W w)
    (hn : P w ≠ 0) (he : dbar W w = P w * conj (P w) * exp (2 * U w)) :
    DifferentiableAt ℝ (fun v => χ v * (traceNumerator Q S W v / P v)) w ∧
      dbar (fun v => χ v * (traceNumerator Q S W v / P v)) w =
        χ w * traceSource P Q S W U w + (traceNumerator Q S W w / P w) * dbar χ w := by
  have hnum : DifferentiableAt ℝ (traceNumerator Q S W) w :=
    ((((hq.restrictScalars ℝ).const_mul 2).mul (hw.pow 2)).sub
      (((hs.restrictScalars ℝ).const_mul 2).mul hw))
  have h : DifferentiableAt ℝ (fun v => traceNumerator Q S W v / P v) w := by
    simpa only [div_eq_mul_inv] using hnum.mul ((hp.inv hn).restrictScalars ℝ)
  exact ⟨hχ.mul h, by rw [dbar_mul hχ h, trace_dbar hp hq hs hw hn he]⟩


/-- A real Fréchet derivative is complex linear at a single point as soon as
its antiholomorphic part vanishes there. -/
theorem hol_of_dbar_zero (hf : DifferentiableAt ℝ f w) (he : dbar f w = 0) :
    DifferentiableAt ℂ f w := by
  let L := fderiv ℝ f w
  have hI : L I = I * L 1 := by
    have he' : L 1 + I * L I = 0 := (div_eq_zero_iff.mp he).resolve_right two_ne_zero
    rw [eq_neg_of_add_eq_zero_left he', mul_neg, ← mul_assoc, I_mul_I]
    ring
  have hd : HasDerivAt f (L 1) w := by
    apply hasDerivAt_iff_hasFDerivAt.mpr
    apply hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt
    apply ContinuousLinearMap.ext
    intro v
    change v * L 1 = L v
    have h : L v = v.re • L 1 + v.im • L I := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp [real_smul]
    rw [h, hI, real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  exact hd.differentiableAt

/-- Before dividing by P, the cancellation holds even at a root. -/
theorem traceNumerator_dbar (hq : DifferentiableAt ℂ Q w)
    (hs : DifferentiableAt ℂ S w) (hw : DifferentiableAt ℝ W w)
    (he : dbar W w = P w * conj (P w) * exp (2 * U w)) :
    dbar (traceNumerator Q S W) w = P w * traceSource P Q S W U w := by
  have hq' := (hq.const_mul 2).restrictScalars ℝ
  have hs' := (hs.const_mul 2).restrictScalars ℝ
  unfold traceNumerator
  simp only [pow_two]
  rw [dbar_sub (hq'.mul (hw.mul hw)) (hs'.mul hw), dbar_mul hq' (hw.mul hw),
    dbar_mul hs' hw, dbar_mul hw hw, dbar_hol (hq.const_mul 2), dbar_hol (hs.const_mul 2),
    he, traceSource]
  ring

private theorem trace_single {N : ℂ → ℂ}
    (hN : DifferentiableAt ℂ N w) (hP : AnalyticAt ℂ P w)
    (hs : deriv P w ≠ 0) (h0 : P w = 0) :
    ∃ l : ℂ, Tendsto (fun v => N v / P v - N w / deriv P w * (v-w)⁻¹)
      (𝓝[≠] w) (𝓝 l) := by
  have hd : DifferentiableAt ℂ (dslope P w) w := by
    have he := hP.eventually_analyticAt
    exact ((Complex.differentiableOn_dslope he).mpr
      (fun _ hv => hv.differentiableAt.differentiableWithinAt)).differentiableAt he
  let H := fun v => N v / dslope P w v
  have hH : DifferentiableAt ℂ H w := hN.div hd (by rwa [dslope_same])
  refine ⟨_, (hasDerivAt_iff_tendsto_slope.mp hH.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hne : v - w ≠ 0 := sub_ne_zero.mpr hv
  rw [slope_def_field, show H v = _ from rfl, show H w = _ from rfl]
  simp only [H, dslope_of_ne P (show v ≠ w from hv), dslope_same, slope_def_field, h0,
    sub_zero, div_div_eq_mul_div]
  rw [sub_div, mul_div_right_comm, mul_div_cancel_right₀ _ hne]
  ring

/-- Subtract the principal parts from N/P on a disk containing finitely
many distinct simple roots. The extension is continuous, even though N
need only satisfy the Cauchy–Riemann equation at the roots. -/
theorem trace_regular {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (N P : ℂ → ℂ) (c : ℂ) (r : ℝ) (ha : Function.Injective a)
    (hzeros : ∀ w ∈ Metric.closedBall c r, P w = 0 ↔ w ∈ Set.range a)
    (hP : ∀ w ∈ Metric.closedBall c r, AnalyticAt ℂ P w)
    (hN : ∀ w ∈ Metric.closedBall c r, DifferentiableAt ℝ N w)
    (hbar : ∀ j, dbar N (a j) = 0)
    (hsimple : ∀ j, deriv P (a j) ≠ 0)
    (hb : ∀ j, b j = N (a j) / deriv P (a j)) :
    ∃ R : ℂ → ℂ, ContinuousOn R (Metric.closedBall c r) ∧
      ∀ w ∈ Metric.closedBall c r, w ∉ Set.range a →
        R w = N w / P w - ∑ j, b j * (w-a j)⁻¹ := by
  classical
  let F := fun w => N w / P w - ∑ j, b j * (w-a j)⁻¹
  let R := fun w => if w ∈ Set.range a then limUnder (𝓝[≠] w) F else F w
  have hR {w} (hw : w ∉ Set.range a) : R w = F w := if_neg hw
  refine ⟨R, ?_, fun _ _ hw => hR hw⟩
  intro w hw
  apply ContinuousAt.continuousWithinAt
  by_cases h : w ∈ Set.range a
  · obtain ⟨j,rfl⟩ := h
    have hj : a j ∈ Set.range a := Set.mem_range_self j
    obtain ⟨l,hl⟩ := trace_single (hol_of_dbar_zero (hN _ hw) (hbar j))
      (hP _ hw) (hsimple j) ((hzeros _ hw).mpr hj)
    let G := fun v => ∑ i ∈ Finset.univ.erase j, b i * (v-a i)⁻¹
    have hG : ContinuousAt G (a j) := by
      unfold ContinuousAt
      apply tendsto_finset_sum
      intro i hi
      exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hi).1.symm)))
    have hf : Tendsto F (𝓝[≠] (a j)) (𝓝 (l - G (a j))) := by
      refine (hl.sub hG.continuousWithinAt.tendsto).congr' (Eventually.of_forall ?_)
      intro v
      unfold F G
      rw [← Finset.add_sum_erase _ (fun i => b i * (v-a i)⁻¹) (Finset.mem_univ j),
        hb j, sub_add_eq_sub_sub]
    have hone : ∀ᶠ v in 𝓝[≠] (a j), ∀ i, v ≠ a i := by
      apply eventually_all.mpr
      intro i
      by_cases hji : j = i
      · subst i
        exact self_mem_nhdsWithin
      exact eventually_ne_nhdsWithin (ha.ne hji)
    rw [← continuousWithinAt_compl_self]
    unfold ContinuousWithinAt
    rw [show R (a j) = limUnder (𝓝[≠] (a j)) F from if_pos hj, hf.limUnder_eq]
    apply hf.congr'
    filter_upwards [hone] with v hv
    exact (hR (show v ∉ Set.range a from fun ⟨i,hi⟩ => hv i hi.symm)).symm
  · have hs : ContinuousAt (fun v => ∑ j, b j * (v-a j)⁻¹) w := by
      unfold ContinuousAt
      apply tendsto_finset_sum
      intro j _
      exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (fun he => h ⟨j,he.symm⟩)))
    have hf : ContinuousAt F w :=
      ((hN _ hw).continuousAt.div (hP _ hw).continuousAt (mt (hzeros _ hw).mp h)).sub hs
    apply hf.congr_of_eventuallyEq
    filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds h] with v hv
    exact hR hv


/-- First Wirtinger derivative of the regularized log density along the base. -/
def baseU (u : ℂ × ℂ → ℝ) (z w : ℂ) := dz (fun t => u (t,w)) z

/-- First Wirtinger derivative of the regularized log density along the fiber. -/
def fiberU (u : ℂ × ℂ → ℝ) (z w : ℂ) := dz (fun t => u (z,t)) w

/-- The exponential form of the right-hand side of (3) after embedding
the real density into the complex scalars. -/
theorem source_ofReal (A : ℂ) (u : ℝ) :
    ↑(‖A‖ ^ 2 * Real.exp (2 * u) : ℝ) = A * conj A * exp (2 * ↑u) := by
  rw [ofReal_mul, Complex.sq_norm, ← mul_conj, ofReal_exp, ofReal_mul, ofReal_ofNat]

end Levi.ConePencil
