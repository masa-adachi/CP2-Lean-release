import Levi.PencilComparison
import Levi.PencilMixed
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Parameter dependence on a chamber of transverse fibers

Section 3 uses the equation for the difference of two logarithmic
densities in a fixed domain. The maximum principle gives a quadratic
barrier estimate on that domain and uniqueness for the linearized
Dirichlet problem. After passing back to the planar chart at the base
parameter, the linearized operator has the form Δ − c with c ≥ 0.

The elliptic compactness input below is stated for sequences of difference
quotients with moving base point. It includes identification of their
subsequential limits with solutions of this boundary problem. It does
not assume differentiability in the parameter. Two real directions give
a continuous real Fréchet derivative on the open parameter chamber.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Levi.Transverse Complex
open scoped ContDiff

variable {D : Set ℂ} {c g u v : ℂ → ℝ}

/-- Comparison for the linearized Dirichlet equation. The functions may
have singular coefficients at the real boundary. -/
theorem linear_compare (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ∀ w ∈ D, 0 ≤ c w)
    (hu : ∀ w ∈ D, ContDiffAt ℝ ∞ u w) (hv : ∀ w ∈ D, ContDiffAt ℝ ∞ v w)
    (he : ∀ w ∈ D, planarLap v w - c w * v w ≤ planarLap u w - c w * u w)
    (htr : ∀ p ∈ frontier D, ∀ δ : ℝ, 0 < δ → ∀ᶠ w in 𝓝[D] p, u w - v w < δ) :
    ∀ w ∈ D, u w ≤ v w := by
  have hs := fun w hw => (hu w hw).sub (hv w hw)
  have hΔ (w) (hw : w ∈ D) (h : 0 < u w - v w) :
      0 ≤ planarLap (fun z => u z - v z) w := by
    rw [planarLap_sub (hu w hw) (hv w hw)]
    linarith [he w hw,mul_nonneg (hc w hw) h.le]
  have ht := compact_positive_levels ho hb (u := fun w => u w - v w)
    (fun w hw => (hs w hw).continuousAt.continuousWithinAt) htr
  exact fun w hw => sub_nonpos.mp (planar_maximum ho hb hs hΔ ht w hw)

/-- A limit of the transported difference quotients in the reference chart. -/
structure Linearized (D : Set ℂ) (c g u : ℂ → ℝ) : Prop where
  smooth : ∀ w ∈ D, ContDiffAt ℝ ∞ u w
  equation : ∀ w ∈ D, planarLap u w - c w * u w = g w
  trace : ∀ p ∈ frontier D, Tendsto u (𝓝[D] p) (𝓝 0)

theorem Linearized.le (hu : Linearized D c g u) (hv : Linearized D c g v)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : ∀ w ∈ D, 0 ≤ c w) :
    ∀ w ∈ D, u w ≤ v w := by
  refine linear_compare ho hb hc hu.smooth hv.smooth (fun w hw => ?_) ?_
  · exact le_of_eq ((hv.equation w hw).trans (hu.equation w hw).symm)
  intro p hp δ hδ
  have ht := (hu.trace p hp).sub (hv.trace p hp)
  rw [sub_zero] at ht
  exact ht.eventually (gt_mem_nhds hδ)

theorem Linearized.unique (hu : Linearized D c g u) (hv : Linearized D c g v)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : ∀ w ∈ D, 0 ≤ c w) :
    EqOn u v D := fun w hw => le_antisymm (hu.le hv ho hb hc w hw) (hv.le hu ho hb hc w hw)

/-- Comparison with a symmetric pair of barriers. On a collar the
forcing vanishes and the barrier may be a multiple of the harmonic height. -/
theorem linear_barrier (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ∀ w ∈ D, 0 ≤ c w)
    (hu : ∀ w ∈ D, ContDiffAt ℝ ∞ u w) (hv : ∀ w ∈ D, ContDiffAt ℝ ∞ v w)
    (he : ∀ w ∈ D, |planarLap u w - c w * u w| ≤ c w * v w - planarLap v w)
    (htr : ∀ p ∈ frontier D, ∀ δ : ℝ, 0 < δ → ∀ᶠ w in 𝓝[D] p, |u w| - v w < δ) :
    ∀ w ∈ D, |u w| ≤ v w := by
  intro w hw
  apply abs_le.mpr
  constructor
  · rw [← zero_sub]
    refine linear_compare (u := fun z => 0 - v z) (v := u) ho hb hc
      (fun z hz => contDiffAt_const.sub (hv z hz)) hu ?_ ?_ w hw
    · intro z hz
      rw [planarLap_sub contDiffAt_const (hv z hz)]
      have hz0 : planarLap (fun _ => 0) z = 0 := by simp [planarLap]
      rw [hz0]
      simp only [zero_sub,mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
      exact (abs_le.mp (he z hz)).2
    · intro p hp δ hδ
      filter_upwards [htr p hp δ hδ] with z hz
      linarith [neg_le_abs (u z)]
  · refine linear_compare ho hb hc hu hv (fun z hz => ?_) ?_ w hw
    · linarith [(abs_le.mp (he z hz)).1]
    · intro p hp δ hδ
      filter_upwards [htr p hp δ hδ] with z hz
      linarith [le_abs_self (u z)]

/-- The quadratic barrier in §3. In the application `B` is a constant
times the distance between the parameters, and `u` is the difference of
the pulled-back solutions. -/
theorem quadratic_bound (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ∀ w ∈ D, 0 ≤ c w) (hu : ∀ w ∈ D, ContDiffAt ℝ ∞ u w)
    {R B : ℝ} (hB : 0 ≤ B) (hR : ∀ w ∈ D, ‖w‖ ≤ R)
    (he : ∀ w ∈ D, |planarLap u w - c w * u w| ≤ 4 * B)
    (htr : ∀ p ∈ frontier D, Tendsto u (𝓝[D] p) (𝓝 0)) :
    ∀ w ∈ D, |u w| ≤ B * R ^ 2 := by
  let v := fun w : ℂ => B * R ^ 2 + (-B) * ‖w‖ ^ 2
  have hv (w : ℂ) (_ : w ∈ D) : ContDiffAt ℝ ∞ v w :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hpos (w) (hw : w ∈ D) : 0 ≤ v w := by
    unfold v
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (hR w hw) 2) hB]
  have hest (w) (hw : w ∈ D) : |planarLap u w - c w * u w| ≤ c w * v w - planarLap v w := by
    rw [show planarLap v w = 4 * (-B) from planarLap_quadratic _ _ _]
    linarith [he w hw,mul_nonneg (hc w hw) (hpos w hw)]
  have ht (p) (hp : p ∈ frontier D) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ w in 𝓝[D] p, |u w| - v w < δ := by
    have hh := (htr p hp).abs
    rw [abs_zero] at hh
    filter_upwards [self_mem_nhdsWithin, hh.eventually (gt_mem_nhds hδ)] with z hz h
    exact (sub_le_self _ (hpos z hz)).trans_lt h
  intro w hw
  apply (linear_barrier ho hb hc hu hv hest ht w hw).trans
  unfold v
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (sq_nonneg _))

/-- Directional quotient with variable base point, for a real parameter
increment on a complex chamber. -/
def paramQuot (F : ℂ → ℝ) (e : ℂ) (p : ℂ × ℝ) : ℝ :=
  (p.2)⁻¹ * (F (p.1 + p.2 • e) - F p.1)

/-- The increment tends to zero through nonzero reals. -/
def paramFilter (z : ℂ) := (𝓝 z) ×ˢ (𝓝[≠] (0:ℝ))

/-- The Schauder compactness and identification step. The map `readout`
can be evaluation at an interior point or a spatial derivative there. -/
structure ParameterLimits (F : ℂ → ℝ) (z e : ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  bounded : Bornology.IsBounded domain
  coeff : ℂ → ℝ
  source : ℂ → ℝ
  nonneg : ∀ w ∈ domain, 0 ≤ coeff w
  readout : (ℂ → ℝ) → ℝ
  local_eq : ∀ {u v}, EqOn u v domain → readout u = readout v
  extract : ∀ p : ℕ → ℂ × ℝ, Tendsto p atTop (paramFilter z) →
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ Linearized domain coeff source u ∧
      Tendsto (fun n => paramQuot F e (p (σ n))) atTop (𝓝 (readout u))

namespace ParameterLimits
variable {F : ℂ → ℝ} {z e : ℂ}

/-- Compactness first gives one limit, then uniqueness gives convergence
along the full joint filter. -/
theorem joint (H : ParameterLimits F z e) :
    ∃ u, Linearized H.domain H.coeff H.source u ∧
      Tendsto (paramQuot F e) (paramFilter z) (𝓝 (H.readout u)) := by
  unfold paramFilter at *
  obtain ⟨p,hp⟩ := ((𝓝 z) ×ˢ (𝓝[≠] (0:ℝ))).exists_seq_tendsto
  obtain ⟨_,u,_,hu,_⟩ := H.extract p hp
  refine ⟨u, hu, tendsto_of_subseq_tendsto ?_⟩
  intro q hq
  obtain ⟨σ,v,_,hv,ht⟩ := H.extract q hq
  rw [H.local_eq (hu.unique hv H.isOpen H.bounded H.nonneg)]
  exact ⟨σ,ht⟩

theorem line (H : ParameterLimits F z e) :
    HasLineDerivAt ℝ F (lineDeriv ℝ F z e) z e ∧
    Tendsto (paramQuot F e) (paramFilter z) (𝓝 (lineDeriv ℝ F z e)) := by
  obtain ⟨u,_,ht⟩ := H.joint
  have hl : HasLineDerivAt ℝ F (H.readout u) z e := by
    rw [hasLineDerivAt_iff_tendsto_slope_zero]
    exact ht.comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [hl.lineDeriv]
  exact ⟨hl,ht⟩


/-- Uniformity in the moving base point gives continuity of the
directional derivative as well. -/
theorem continuous_line (H : ParameterLimits F z e)
    (hn : ∀ᶠ y in 𝓝 z, Nonempty (ParameterLimits F y e)) :
    ContinuousAt (fun y => lineDeriv ℝ F y e) z := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp H.line.2 (ε/2) (half_pos hε))
  filter_upwards [ha,hn] with y hy hny
  obtain ⟨K⟩ := hny
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (K.line.1.tendsto_slope_zero.dist
    (tendsto_const_nhds (x := lineDeriv ℝ F z e))) ?_
  filter_upwards [hb] with t ht
  exact (hab hy ht).le

/-- A bound for the derivative along a collar follows by passing the
finite difference estimate to the limit. One may take `B = C * y`. -/
theorem line_bound (H : ParameterLimits F z e) {B : ℝ}
    (hd : ∀ᶠ t : ℝ in 𝓝[≠] 0, |F (z + t • e) - F z| ≤ |t| * B) :
    |lineDeriv ℝ F z e| ≤ B := by
  refine le_of_tendsto H.line.1.tendsto_slope_zero.abs ?_
  filter_upwards [self_mem_nhdsWithin,hd] with t ht hh
  have hn : 0 < |t| := abs_pos.mpr ht
  rw [smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ hn]
  exact hh

private theorem increment (H : ParameterLimits F z e) {ε : ℝ} (hε : 0 < ε)
    {y : ℂ → ℂ} {t : ℂ → ℝ} (hy : Tendsto y (𝓝 0) (𝓝 z))
    (ht : Tendsto t (𝓝 0) (𝓝 0)) :
    ∀ᶠ h in 𝓝 (0:ℂ),
      ‖F (y h + t h • e) - F (y h) - t h * lineDeriv ℝ F z e‖ ≤ ε * |t h| := by
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp H.line.2 ε hε)
  filter_upwards [hy.eventually ha, ht.eventually (eventually_nhdsWithin_iff.mp hb)]
    with h hh hh'
  by_cases hn : t h = 0
  · simp [hn]
  have hq := hab hh (hh' hn)
  rw [dist_eq_norm] at hq
  convert mul_le_mul_of_nonneg_right hq.le (abs_nonneg (t h)) using 1
  rw [← Real.norm_eq_abs, ← norm_mul]
  congr 1
  unfold paramQuot
  dsimp
  field_simp

/-- The two real directions determine the Fréchet derivative of a
scalar observable on the complex parameter plane. -/
def differential (F : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  lineDeriv ℝ F z 1 • reCLM + lineDeriv ℝ F z I • imCLM

theorem frechet (Hx : ParameterLimits F z 1) (Hy : ParameterLimits F z I) :
    HasFDerivAt F (differential F z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have tx : Tendsto re (𝓝 0) (𝓝 0) := continuous_re.continuousAt
  have ty : Tendsto im (𝓝 0) (𝓝 0) := continuous_im.continuousAt
  have tm : Tendsto (fun h : ℂ => z + h.re • (1:ℂ)) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x := z)).add (tx.smul (tendsto_const_nhds (x := (1:ℂ))))
  filter_upwards [Hx.increment (half_pos hε) tendsto_const_nhds tx,
    Hy.increment (half_pos hε) tm ty] with h hx hy
  have hh : z + h.re • (1:ℂ) + h.im • I = z + h := by
    rw [add_assoc, real_smul, real_smul, mul_one, re_add_im]
  rw [hh] at hy
  have hsum := (norm_add_le _ _).trans (add_le_add hx hy)
  have hbound : ε / 2 * |h.re| + ε / 2 * |h.im| ≤ ε * ‖h‖ := by
    linarith [mul_le_mul_of_nonneg_left (abs_re_le_norm h) hε.le,
      mul_le_mul_of_nonneg_left (abs_im_le_norm h) hε.le]
  apply le_trans _ (hsum.trans hbound)
  refine le_of_eq (congrArg norm ?_)
  simp only [differential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, reCLM_apply, imCLM_apply]
  ring

/-- Continuous parameter differentiation from compactness in the two
coordinate directions. No mixed second parameter derivative is needed. -/
theorem continuous_parameter {V : Set ℂ} (ho : IsOpen V)
    (hx : ∀ z ∈ V, Nonempty (ParameterLimits F z 1))
    (hy : ∀ z ∈ V, Nonempty (ParameterLimits F z I)) : ContDiffOn ℝ 1 F V := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho,
    contDiffOn_zero]
  have hd (z) (hz : z ∈ V) := (hx z hz).some.frechet (hy z hz).some
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hc : ContinuousOn (differential F) V := by
    intro z hz
    have hV : ∀ᶠ y in 𝓝 z, y ∈ V := ho.mem_nhds hz
    have hex := (hx z hz).some.continuous_line (hV.mono hx)
    have hey := (hy z hz).some.continuous_line (hV.mono hy)
    exact ((hex.smul (continuousAt_const (y := reCLM))).add
      (hey.smul (continuousAt_const (y := imCLM)))).continuousWithinAt
  exact hc.congr (fun z hz => (hd z hz).fderiv)

end ParameterLimits

/-- The difference of the Liouville terms has a nonnegative zeroth-order
coefficient. At equality the chosen coefficient is the derivative. -/
def liouvilleSecant (a u v : ℝ) : ℝ :=
  if u = v then 2 * a * Real.exp (2 * u)
  else a * ((Real.exp (2 * v) - Real.exp (2 * u)) / (v - u))

theorem liouvilleSecant_nonneg {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    0 ≤ liouvilleSecant a u v := by
  unfold liouvilleSecant
  split
  · positivity
  apply mul_nonneg ha
  rcases le_total u v with h|h
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h zero_le_two))) (sub_nonneg.mpr h)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h zero_le_two))) (sub_nonpos.mpr h)

theorem liouvilleSecant_mul (a u v : ℝ) :
    liouvilleSecant a u v * (v-u) = a * (Real.exp (2*v) - Real.exp (2*u)) := by
  by_cases h : u = v
  · simp [h]
  rw [liouvilleSecant, if_neg h, mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

/-- Pointwise subtraction of two equations, with all changes in the
coefficients and the transported operator gathered in the forcing. -/
theorem difference_equation {a a' b b' U V LU LV E : ℝ}
    (hu : LU = a * Real.exp (2 * U) + b)
    (hv : LV = a' * Real.exp (2 * V) + b' + E) :
    LV - LU - liouvilleSecant a U V * (V-U) =
      (a' - a) * Real.exp (2 * V) + (b' - b) + E := by
  rw [hu,hv,liouvilleSecant_mul]
  ring

variable {U : ℂ → ℂ → ℝ} {z e : ℂ}

/-- The whole difference quotient, considered as a function on the fiber. -/
def fiberQuot (U : ℂ → ℂ → ℝ) (e : ℂ) (p : ℂ × ℝ) (w : ℂ) : ℝ :=
  paramQuot (fun y => U y w) e p

/-- Analytic inputs before passing to the linearized problem. The
residual is evaluated in the planar chart at the limiting parameter.
Only pointwise extraction of the functions and their Laplacians is
needed for the scalar conclusion. Interior smooth compactness gives
these limits. The collar condition follows, for example, from a uniform
bound by a constant times the height. -/
structure QuotientControl (U : ℂ → ℂ → ℝ) (z e : ℂ) (D : Set ℂ) (c g : ℂ → ℝ) : Prop where
  nonneg : ∀ w ∈ D, 0 ≤ c w
  residual : ∀ w ∈ D, Tendsto
    (fun p => planarLap (fiberQuot U e p) w - c w * fiberQuot U e p w)
    (paramFilter z) (𝓝 (g w))
  collar : ∀ x ∈ frontier D, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ w in 𝓝[D] x, ∀ᶠ p in paramFilter z, |fiberQuot U e p w| ≤ δ
  compact : ∀ p : ℕ → ℂ × ℝ, Tendsto p atTop (paramFilter z) →
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ ∀ w ∈ D,
      ContDiffAt ℝ ∞ u w ∧
      Tendsto (fun n => fiberQuot U e (p (σ n)) w) atTop (𝓝 (u w)) ∧
      Tendsto (fun n => planarLap (fiberQuot U e (p (σ n))) w) atTop (𝓝 (planarLap u w))

/-- A limit satisfies both the linearized equation and the homogeneous
boundary condition. Neither condition is assumed of the limiting function. -/
theorem QuotientControl.linearized (H : QuotientControl U z e D c g)
    {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z))
    (hu : ∀ w ∈ D, ContDiffAt ℝ ∞ u w ∧
      Tendsto (fun n => fiberQuot U e (p n) w) atTop (𝓝 (u w)) ∧
      Tendsto (fun n => planarLap (fiberQuot U e (p n)) w) atTop (𝓝 (planarLap u w))) :
    Linearized D c g u where
  smooth w hw := (hu w hw).1
  equation w hw := by
    obtain ⟨_,hval,hlap⟩ := hu w hw
    exact tendsto_nhds_unique (hlap.sub (hval.const_mul (c w))) ((H.residual w hw).comp hp)
  trace x hx := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,H.collar x hx (ε/2) (half_pos hε)] with w hw hh
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (le_of_tendsto (hu w hw).2.1.abs (hp.eventually hh)) (half_lt_self hε)

/-- Specialization to evaluation at any fixed interior point. -/
def QuotientControl.atPoint (H : QuotientControl U z e D c g) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {w : ℂ} (hw : w ∈ D) :
    ParameterLimits (fun y => U y w) z e where
  domain := D
  isOpen := ho
  bounded := hb
  coeff := c
  source := g
  nonneg := H.nonneg
  readout f := f w
  local_eq h := h hw
  extract p hp := by
    obtain ⟨σ,u,hσ,hu⟩ := H.compact p hp
    exact ⟨σ,u,hσ,H.linearized (hp.comp hσ.tendsto_atTop) hu,(hu w hw).2.1⟩

/-- Scalar parameter regularity in the interior from the full fields.
Both the coefficient and the forcing may depend on the base point and
the coordinate direction. -/
theorem parameter_C1 {V : Set ℂ} (hV : IsOpen V) (ho : IsOpen D)
    (hb : Bornology.IsBounded D)
    (h : ∀ z ∈ V, ∀ e ∈ ({1,I} : Set ℂ), ∃ c g, QuotientControl U z e D c g)
    {w : ℂ} (hw : w ∈ D) : ContDiffOn ℝ 1 (fun y => U y w) V := by
  apply ParameterLimits.continuous_parameter hV
  · intro z hz
    obtain ⟨_,_,H⟩ := h z hz 1 (by simp)
    exact ⟨H.atPoint ho hb hw⟩
  · intro z hz
    obtain ⟨_,_,H⟩ := h z hz I (by simp)
    exact ⟨H.atPoint ho hb hw⟩


/-- The moving-point version of the interior compactness hypothesis.
For a spatial derivative, the readout in `base` is the corresponding
derivative at the limiting point. -/
structure MovingLimits (U : ℂ → ℂ → ℝ) (x : ℂ × ℂ) (e : ℂ) where
  base : ParameterLimits (fun z => U z x.2) x.1 e
  extract : ∀ p : ℕ → (ℂ × ℂ) × ℝ, Tendsto p atTop (𝓝 x ×ˢ 𝓝[≠] (0:ℝ)) →
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧
      Linearized base.domain base.coeff base.source u ∧
      Tendsto (fun n => fiberQuot U e ((p (σ n)).1.1,(p (σ n)).2) (p (σ n)).1.2)
        atTop (𝓝 (base.readout u))

/-- Tracking moving interior points when interior convergence is locally uniform. -/
def QuotientControl.moving (H : QuotientControl U z e D c g) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {w : ℂ} (hw : w ∈ D)
    (hcompact : ∀ (p : ℕ → ℂ × ℝ) (v : ℕ → ℂ), Tendsto p atTop (paramFilter z) →
      Tendsto v atTop (𝓝 w) → ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧
        (∀ y ∈ D, ContDiffAt ℝ ∞ u y ∧
          Tendsto (fun n => fiberQuot U e (p (σ n)) y) atTop (𝓝 (u y)) ∧
          Tendsto (fun n => planarLap (fiberQuot U e (p (σ n))) y) atTop (𝓝 (planarLap u y))) ∧
        Tendsto (fun n => fiberQuot U e (p (σ n)) (v (σ n))) atTop (𝓝 (u w))) :
    MovingLimits U (z,w) e where
  base := H.atPoint ho hb hw
  extract p hp := by
    let q := fun n => ((p n).1.1,(p n).2)
    have hq : Tendsto q atTop (paramFilter z) := hp.fst.fst_nhds.prodMk hp.snd
    obtain ⟨σ,u,hσ,hu,ht⟩ := hcompact q (fun n => (p n).1.2) hq hp.fst.snd_nhds
    exact ⟨σ,u,hσ,H.linearized (hq.comp hσ.tendsto_atTop) hu,ht⟩

namespace MovingLimits
variable {x : ℂ × ℂ}

def along (U : ℂ → ℂ → ℝ) (e : ℂ) (x : ℂ × ℂ) := lineDeriv ℝ (fun z => U z x.2) x.1 e

theorem joint (H : MovingLimits U x e) :
    Tendsto (fun p : (ℂ × ℂ) × ℝ => fiberQuot U e (p.1.1,p.2) p.1.2)
      (𝓝 x ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (along U e x)) := by
  obtain ⟨u,hu,ht⟩ := H.base.joint
  haveI : (paramFilter x.1).NeBot := by unfold paramFilter; infer_instance
  have he : along U e x = H.base.readout u :=
    tendsto_nhds_unique H.base.line.2 ht
  rw [he]
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨σ,v,_,hv,htv⟩ := H.extract p hp
  rw [H.base.local_eq (hu.unique hv H.base.isOpen H.base.bounded H.base.nonneg)]
  exact ⟨σ,htv⟩

theorem continuous_along (H : MovingLimits U x e)
    (hn : ∀ᶠ y in 𝓝 x, Nonempty (MovingLimits U y e)) : ContinuousAt (along U e) x := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp H.joint (ε/2) (half_pos hε))
  filter_upwards [ha,hn] with y hy hny
  obtain ⟨K⟩ := hny
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (K.base.line.1.tendsto_slope_zero.dist
    (tendsto_const_nhds (x := along U e x))) ?_
  filter_upwards [hb] with t ht
  exact (hab hy ht).le

private theorem increment (H : MovingLimits U x e) {ε : ℝ} (hε : 0 < ε)
    {y : ℂ × ℂ → ℂ × ℂ} {t : ℂ × ℂ → ℝ} (hy : Tendsto y (𝓝 0) (𝓝 x))
    (ht : Tendsto t (𝓝 0) (𝓝 0)) :
    ∀ᶠ h in 𝓝 (0 : ℂ × ℂ),
      ‖U ((y h).1 + t h • e) (y h).2 - U (y h).1 (y h).2 - t h * along U e x‖ ≤ ε * |t h| := by
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp H.joint ε hε)
  filter_upwards [hy.eventually ha, ht.eventually (eventually_nhdsWithin_iff.mp hb)]
    with h hh hh'
  by_cases hn : t h = 0
  · simp [hn]
  have hq := hab hh (hh' hn)
  rw [dist_eq_norm] at hq
  convert mul_le_mul_of_nonneg_right hq.le (abs_nonneg (t h)) using 1
  rw [← Real.norm_eq_abs, ← norm_mul]
  congr 1
  unfold fiberQuot paramQuot
  dsimp
  field_simp

/-- The spatial derivative is taken on a fixed fiber. -/
def spatial (U : ℂ → ℂ → ℝ) (x : ℂ × ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ (U x.1) x.2

def jointDifferential (U : ℂ → ℂ → ℝ) (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (along U 1 x • reCLM + along U I x • imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (spatial U x).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- Varying first the spatial point and then the two parameter coordinates
handles a simultaneous increment in both variables. -/
theorem frechet (Hx : MovingLimits U x 1) (Hy : MovingLimits U x I)
    (hw : DifferentiableAt ℝ (U x.1) x.2) :
    HasFDerivAt (fun y : ℂ × ℂ => U y.1 y.2) (jointDifferential U x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  have tx : Tendsto (fun h : ℂ × ℂ => h.1.re) (𝓝 0) (𝓝 0) :=
    (continuous_re.comp continuous_fst).continuousAt
  have ty : Tendsto (fun h : ℂ × ℂ => h.1.im) (𝓝 0) (𝓝 0) :=
    (continuous_im.comp continuous_fst).continuousAt
  have tw : Tendsto (@Prod.snd ℂ ℂ) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have ts : Tendsto (fun h : ℂ × ℂ => x.2 + h.2) (𝓝 0) (𝓝 x.2) := by
    simpa using (tendsto_const_nhds (x := x.2)).add tw
  have tm : Tendsto (fun h : ℂ × ℂ => x.1 + h.1.re • (1:ℂ)) (𝓝 0) (𝓝 x.1) := by
    simpa using (tendsto_const_nhds (x := x.1)).add (tx.smul_const (1:ℂ))
  have hs := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hw.hasFDerivAt) hδ
  filter_upwards [Hx.increment (x := (x.1,x.2)) hδ (tendsto_const_nhds.prodMk_nhds ts) tx,
    Hy.increment (x := (x.1,x.2)) hδ (tm.prodMk_nhds ts) ty,tw.eventually hs] with h hx hy hv
  have hh : x.1 + h.1.re • (1:ℂ) + h.1.im • I = x.1 + h.1 := by
    rw [add_assoc, real_smul, real_smul, mul_one, re_add_im]
  rw [hh] at hy
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hv)
  have hbound : ε/3 * |h.1.re| + ε/3 * |h.1.im| + ε/3 * ‖h.2‖ ≤ ε * ‖h‖ := by
    have h₁ := (abs_re_le_norm h.1).trans (norm_fst_le h)
    have h₂ := (abs_im_le_norm h.1).trans (norm_fst_le h)
    linarith [mul_le_mul_of_nonneg_left h₁ hε.le,
      mul_le_mul_of_nonneg_left h₂ hε.le, mul_le_mul_of_nonneg_left (norm_snd_le h) hε.le]
  apply le_trans _ (hsum.trans hbound)
  refine le_of_eq (congrArg norm ?_)
  simp only [jointDifferential, spatial, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, show (ContinuousLinearMap.fst ℝ ℂ ℂ) h = h.1 from rfl,
    show (ContinuousLinearMap.snd ℝ ℂ ℂ) h = h.2 from rfl,
    ContinuousLinearMap.smul_apply, smul_eq_mul, reCLM_apply, imCLM_apply,Prod.fst_add,Prod.snd_add]
  ring

/-- Joint interior regularity of the observable. The smooth spatial estimates
enter as differentiability on individual fibers and continuity of the
spatial derivative. Parameter differentiability follows from extraction. -/
theorem joint_C1 {W : Set (ℂ × ℂ)} (ho : IsOpen W)
    (hx : ∀ x ∈ W, Nonempty (MovingLimits U x 1))
    (hy : ∀ x ∈ W, Nonempty (MovingLimits U x I))
    (hw : ∀ x ∈ W, DifferentiableAt ℝ (U x.1) x.2) (hc : ContinuousOn (spatial U) W) :
    ContDiffOn ℝ 1 (fun y : ℂ × ℂ => U y.1 y.2) W := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho,
    contDiffOn_zero]
  have hd (x) (h : x ∈ W) := (hx x h).some.frechet (hy x h).some (hw x h)
  refine ⟨fun x h => (hd x h).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hdir : ContinuousOn (fun x => along U 1 x • reCLM + along U I x • imCLM) W := by
    intro x h
    have hW : ∀ᶠ y in 𝓝 x, y ∈ W := ho.mem_nhds h
    have ex := (hx x h).some.continuous_along (hW.mono hx)
    have ey := (hy x h).some.continuous_along (hW.mono hy)
    have ha := (ex.smul (continuousAt_const (y := reCLM))).add
      (ey.smul (continuousAt_const (y := imCLM)))
    exact ha.continuousWithinAt
  have hdiff : ContinuousOn (jointDifferential U) W :=
    (hdir.clm_comp (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℂ ℂ))).add
      (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℂ ℂ)))
  exact hdiff.congr (fun x h => (hd x h).fderiv)


/-- Hypotheses for one scalar observable, such as the reduced density
or an individual spatial derivative. -/
structure Estimates (U : ℂ → ℂ → ℝ) (W : Set (ℂ × ℂ)) : Prop where
  real_dir : ∀ x ∈ W, Nonempty (MovingLimits U x 1)
  imag_dir : ∀ x ∈ W, Nonempty (MovingLimits U x I)
  fiber : ∀ x ∈ W, DifferentiableAt ℝ (U x.1) x.2
  gradient : ContinuousOn (spatial U) W

variable {W : Set (ℂ × ℂ)}

theorem Estimates.C1 (h : Estimates U W) (ho : IsOpen W) :
    ContDiffOn ℝ 1 (fun y : ℂ × ℂ => U y.1 y.2) W :=
  joint_C1 ho h.real_dir h.imag_dir h.fiber h.gradient

/-- First spatial derivative in an arbitrary real direction. -/
def directional (U : ℂ → ℂ → ℝ) (v z w : ℂ) := fderiv ℝ (U z) w v

private theorem split_real (L : ℂ →L[ℝ] ℝ) : L = L 1 • reCLM + L I • imCLM := by
  ext h
  have hh : h.re • (1:ℂ) + h.im • I = h := by
    rw [real_smul,real_smul,mul_one,re_add_im]
  have he := congrArg L hh
  rw [map_add,map_smul,map_smul] at he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    reCLM_apply,imCLM_apply,smul_eq_mul] at *
  rw [← he]
  ring

/-- The hypotheses on the first spatial jets now yield exactly the
regularity used to commute one parameter derivative with a fiber derivative. -/
theorem mixed_regular (ho : IsOpen W) (h : Estimates U W)
    (hx : Estimates (directional U 1) W) (hy : Estimates (directional U I) W)
    {w : ℂ} (hp : (z,w) ∈ W) :
    MixedRegular (fun x => (U x.1 x.2 : ℂ)) z w := by
  have hm := ho.mem_nhds hp
  refine ⟨ofRealCLM.contDiff.contDiffAt.comp (z,w) ((h.C1 ho).contDiffAt hm), ?_⟩
  have hd : ContDiffAt ℝ 1 (spatial U) (z,w) := by
    have ha := ((hx.C1 ho).contDiffAt hm).smul (contDiffAt_const (c := reCLM))
    have hb := ((hy.C1 ho).contDiffAt hm).smul (contDiffAt_const (c := imCLM))
    apply (ha.add hb).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => split_real (spatial U x)
  apply ((contDiffAt_const (c := ofRealCLM)).clm_comp hd).congr_of_eventuallyEq
  filter_upwards [hm] with x hx'
  exact (ofRealCLM.hasFDerivAt.comp x.2 (h.fiber x hx').hasFDerivAt).fderiv

end MovingLimits
end Levi.ConePencil
