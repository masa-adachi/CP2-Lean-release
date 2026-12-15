import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From uniform Taylor remainders to an analytic tube

Part VI, pp. 6–7, starting with linearized holonomy in a plaque chart. For a fixed
nonzero transverse parameter `t`, translate the logarithmic coordinate by
a logarithm of `t`, so the tube variable becomes `exp z`. All estimates
below are uniform in the entire imaginary direction. No convergence of
the sequence of Taylor polynomials is assumed.
-/

noncomputable section
namespace Levi.Tube

open Set Filter Asymptotics Bornology
open scoped Topology Filter Real

/-- An all-orders estimate for the difference of two lifts. -/
def Flat (D : ℂ → ℂ) (R : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re < R →
    ‖D z‖ ≤ C * Real.exp z.re ^ n

/-- `n = 0` means boundedness. For positive `n` we retain the terms of
degree strictly less than `n`, with an order `n` remainder. -/
def HasExpansion (F : ℂ → ℂ) (c : ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re < R →
    ‖F z - ∑ j ∈ Finset.range n, c j * Complex.exp z ^ j‖ ≤ C * Real.exp z.re ^ n

variable {F G D : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ}

/-- The triangle inequality cancels the entire common polynomial. -/
theorem HasExpansion.sub (hf : HasExpansion F c R) (hg : HasExpansion G c R) :
    Flat (fun z => F z - G z) R := by
  intro n
  obtain ⟨A, hA, ha⟩ := hf n
  obtain ⟨B, hB, hb⟩ := hg n
  refine ⟨A + B, add_nonneg hA hB, fun z hz => ?_⟩
  let P := ∑ j ∈ Finset.range n, c j * Complex.exp z ^ j
  dsimp only
  rw [add_mul, ← sub_sub_sub_cancel_right (F z) (G z) P]
  exact (norm_sub_le _ _).trans (add_le_add (ha z hz) (hb z hz))

/-- Reflection about an interior vertical line converts the uniform
order estimates into the superexponential decay used by mathlib. -/
theorem Flat.reflected_decay (h : Flat D R) {r : ℝ} (hr : r < R) :
    SuperpolynomialDecay atTop Real.exp (fun x : ℝ => ‖D ((r : ℂ) - x)‖) := by
  apply (superpolynomialDecay_iff_abs_isBoundedUnder _ Real.tendsto_exp_atTop).mpr
  intro n
  obtain ⟨C, _, hc⟩ := h n
  refine ⟨C * Real.exp r ^ n, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hxr : ((r : ℂ) - x).re < R := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos x).le n) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (hc _ hxr) (pow_nonneg (Real.exp_pos x).le n)).trans_eq ?_
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Real.exp_sub, div_pow]
  have hx' := Real.exp_ne_zero x
  field_simp

/-- Uniqueness of a flat holomorphic function on the open left half-plane.
For a given point we reflect in a line strictly inside the domain,
so continuity on the new boundary follows from holomorphicity. -/
theorem Flat.vanish (h : Flat D R) (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ D z)
    {w : ℂ} (hw : w.re < R) : D w = 0 := by
  obtain ⟨r, hwr, hr⟩ := exists_between hw
  let f := fun z : ℂ => D ((r : ℂ) - z)
  have hp : ∀ z : ℂ, 0 ≤ z.re → ((r : ℂ) - z).re < R := by
    intro z hz
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hd' : DiffContOnCl ℂ f {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOf_lt_re]
    intro z hz
    exact ((hd _ (hp z hz)).comp z ((differentiableAt_const (r : ℂ)).sub
      differentiableAt_id)).differentiableWithinAt
  obtain ⟨C, _, hc⟩ := h 0
  have hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C := fun z hz => by
    simpa only [pow_zero, mul_one] using hc _ (hp z hz)
  have hg : ∃ p < (2 : ℝ), ∃ B : ℝ,
      f =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ p) := by
    refine ⟨0, by norm_num, 0, IsBigO.of_bound C ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)
    simpa using hb z (le_of_lt hz)
  have hi : ∃ C, ∀ x : ℝ, ‖f (x * Complex.I)‖ ≤ C := ⟨C, fun x => hb _ (by simp)⟩
  have he := PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
    hd' hg (h.reflected_decay hr) hi
  have hz : 0 ≤ ((r : ℂ) - w).re := by simpa using sub_nonneg.mpr hwr.le
  simpa [f] using he (show (r : ℂ) - w ∈ {z : ℂ | 0 ≤ z.re} from hz)

/-- Uniform all-orders asymptotic data determine the holomorphic lift,
even for two different choices of transverse parameter after recentering. -/
theorem HasExpansion.unique (hf : HasExpansion F c R) (hg : HasExpansion G c R)
    (hdf : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z)
    (hdg : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ G z)
    {z : ℂ} (hz : z.re < R) : F z = G z :=
  sub_eq_zero.mp ((hf.sub hg).vanish (fun w hw => (hdf w hw).sub (hdg w hw)) hz)

theorem HasExpansion.shift (hf : HasExpansion F c R) {T : ℂ} (hT : Complex.exp T = 1) :
    HasExpansion (fun z => F (z + T)) c R := by
  have hr : T.re = 0 := by
    apply Real.exp_eq_exp.mp
    rw [← Complex.norm_exp, hT, norm_one, Real.exp_zero]
  intro n
  obtain ⟨C, hC, hc⟩ := hf n
  refine ⟨C, hC, fun z hz => ?_⟩
  simpa [Complex.exp_add, hT, hr] using hc (z + T) (by simpa [hr] using hz)

/-- The lift is constant on all fibers of the exponential. -/
theorem HasExpansion.eq_of_exp_eq (hf : HasExpansion F c R)
    (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z)
    {z w : ℂ} (hz : z.re < R) (he : Complex.exp w = Complex.exp z) :
    F w = F z := by
  have hT := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he
  have hr : (w - z).re = 0 := by
    apply Real.exp_eq_exp.mp
    rw [← Complex.norm_exp, hT, norm_one, Real.exp_zero]
  have hd' : ∀ u : ℂ, u.re < R → DifferentiableAt ℂ (fun v => F (v + (w - z))) u :=
    fun u hu => (hd (u + (w - z)) (by rw [Complex.add_re, hr, add_zero]; exact hu)).comp u
      (differentiableAt_id.add_const _)
  simpa using (hf.shift hT).unique hf hd' hd hz

theorem HasExpansion.periodic (hf : HasExpansion F c R)
    (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z)
    {z : ℂ} (hz : z.re < R) : F (z + 2 * π * Complex.I) = F z :=
  hf.eq_of_exp_eq hd hz (by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])

/-- The candidate descent uses the principal logarithm only as a
choice of lift. Its jump will disappear by equality on exponential fibers. -/
def descend (F : ℂ → ℂ) (c : ℕ → ℂ) (u : ℂ) : ℂ :=
  if u = 0 then c 0 else F (Complex.log u)

theorem log_in_half_plane {u : ℂ} (hu : u ≠ 0) (hr : ‖u‖ < Real.exp R) :
    (Complex.log u).re < R := by
  rw [Complex.log_re]
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hu)).mpr hr

theorem HasExpansion.descend_exp (hf : HasExpansion F c R)
    (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z)
    {z : ℂ} (hz : z.re < R) : descend F c (Complex.exp z) = F z := by
  rw [descend, if_neg (Complex.exp_ne_zero _)]
  exact hf.eq_of_exp_eq hd hz (Complex.exp_log (Complex.exp_ne_zero _))

/-- The quadratic remainder gives the derivative at the removable
point directly. In the tube application `c 0 = 0` and `c 1 ≠ 0`. -/
theorem HasExpansion.descend_deriv (hf : HasExpansion F c R) :
    HasDerivAt (descend F c) (c 1) 0 := by
  obtain ⟨C, _, hC⟩ := hf 2
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun u : ℂ => C * ‖u‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuousAt_const.mul continuousAt_id.norm :
      ContinuousAt (fun u : ℂ => C * ‖u‖) 0).continuousWithinAt (s := {(0 : ℂ)}ᶜ)
      |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have hb : ∀ᶠ u : ℂ in 𝓝[≠] 0, ‖u‖ < Real.exp R :=
    (continuousAt_id.norm.tendsto.eventually (gt_mem_nhds (by simp [Real.exp_pos R] :
      ‖(0 : ℂ)‖ < Real.exp R))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hb] with u hu hr
  change u ≠ 0 at hu
  have h := hC _ (log_in_half_plane hu hr)
  rw [Complex.log_re, Real.exp_log (norm_pos_iff.mpr hu), Complex.exp_log hu] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, mul_one, pow_one] at h
  rw [slope_def_field, descend, if_neg hu, descend, if_pos rfl, sub_zero,
    div_sub' hu, mul_comm u, sub_sub, norm_div, div_le_iff₀ (norm_pos_iff.mpr hu)]
  convert h using 1
  ring

/-- A local branch `log(v/u) + log u` works even at the principal cut. -/
theorem HasExpansion.descend_diff (hf : HasExpansion F c R)
    (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z)
    {u : ℂ} (hr : ‖u‖ < Real.exp R) : DifferentiableAt ℂ (descend F c) u := by
  by_cases hu : u = 0
  · subst u; exact hf.descend_deriv.differentiableAt
  let L := fun v : ℂ => Complex.log (v / u) + Complex.log u
  have hL : DifferentiableAt ℂ L u :=
    ((differentiableAt_id.div_const u).clog (by simp [hu])).add_const _
  have hd' : DifferentiableAt ℂ F (L u) := by
    simpa [L, hu] using hd _ (log_in_half_plane hu hr)
  apply (hd'.comp u hL).congr_of_eventuallyEq
  have hb : ∀ᶠ v in 𝓝 u, ‖v‖ < Real.exp R :=
    continuousAt_id.norm.tendsto.eventually (gt_mem_nhds hr)
  filter_upwards [hb, eventually_ne_nhds hu] with v hv hv'
  suffices F (L v) = F (Complex.log v) by
    simpa only [descend, if_neg hv', Function.comp_apply] using this.symm
  apply hf.eq_of_exp_eq hd (log_in_half_plane hv' hv)
  unfold L
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hv' hu),
    Complex.exp_log hu, Complex.exp_log hv', div_mul_cancel₀ _ hu]

/-- Holomorphic factorization of the entire half-plane lift with the
prescribed center and first derivative on the full disk. -/
theorem HasExpansion.factor (hf : HasExpansion F c R)
    (hd : ∀ z : ℂ, z.re < R → DifferentiableAt ℂ F z) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp R)) ∧
      H 0 = c 0 ∧ HasDerivAt H (c 1) 0 ∧
      ∀ z : ℂ, z.re < R → F z = H (Complex.exp z) := by
  refine ⟨descend F c, ?_, by simp [descend], hf.descend_deriv,
    fun _ hz => (hf.descend_exp hd hz).symm⟩
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro u hu
  exact (hf.descend_diff hd (by simpa [Metric.mem_ball] using hu)).differentiableWithinAt

/-- A common analytic coordinate for a nonempty family of lifts, with
a local analytic inverse. All lifts use the common logarithmic variable
and the same all-orders coefficients on a common half-plane. -/
theorem common_chart {ι : Type*} [Nonempty ι] {f : ι → ℂ → ℂ}
    (h : ∀ i, HasExpansion (f i) c R)
    (hd : ∀ i z, z.re < R → DifferentiableAt ℂ (f i) z)
    (h₀ : c 0 = 0) (h₁ : c 1 ≠ 0) :
    ∃ H J : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp R)) ∧
      H 0 = 0 ∧ HasDerivAt H (c 1) 0 ∧
      (∀ i z, z.re < R → f i z = H (Complex.exp z)) ∧
      AnalyticAt ℂ J 0 ∧ (∀ᶠ u in 𝓝 0, J (H u) = u) ∧
      (∀ᶠ v in 𝓝 0, H (J v) = v) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨H, hH, h0, hD, hE⟩ := (h i).factor (hd i)
  have hz : H 0 = 0 := h0.trans h₀
  have ha : AnalyticAt ℂ H 0 := hH 0 (Metric.mem_ball_self (Real.exp_pos _))
  have hs : HasStrictDerivAt H (c 1) 0 := by
    obtain ⟨p, hp⟩ := ha
    exact hp.hasStrictDerivAt.congr_deriv (hp.hasDerivAt.unique hD)
  have hI := hs.hasStrictFDerivAt_equiv h₁
  refine ⟨H, (hI.toPartialHomeomorph H).symm, hH, hz, hD, ?_, ?_,
    hI.eventually_left_inverse, ?_⟩
  · exact fun j z hzr => ((h j).unique (h i) (hd j) (hd i) hzr).trans (hE z hzr)
  · have hJ := (hI.toPartialHomeomorph H).analyticAt_symm'
      hI.mem_toPartialHomeomorph_source ha hI.hasFDerivAt.fderiv
    simpa only [hI.toPartialHomeomorph_coe, hz] using hJ
  · have hr := hI.eventually_right_inverse
    rw [hz] at hr
    exact hr

/-- In a chart where one real holonomy germ is multiplication by a
positive strict contraction, all commuting differentiable germs fixing
zero are linear, also if their own multiplier is negative. -/
theorem linear_centralizer {g : ℝ → ℝ} {a l r : ℝ} (h0 : g 0 = 0)
    (hg : HasDerivAt g a 0) (hl : 0 < l) (hlt : l < 1)
    (hc : ∀ t, |t| < r → g (l * t) = l * g t) {x : ℝ} (hx : |x| < r) :
    g x = a * x := by
  by_cases hx0 : x = 0
  · simp [hx0, h0]
  have hh (n : ℕ) : |l ^ n * x| < r := by
    rw [abs_mul, abs_of_pos (pow_pos hl n)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl.le hlt.le)) hx
  have hi (n : ℕ) : g (l ^ n * x) = l ^ n * g x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hc _ (hh n), ih, mul_assoc]
  have ht : Tendsto (fun n : ℕ => l ^ n * x) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hlt).mul_const x,
      Eventually.of_forall (fun n => mul_ne_zero (pow_ne_zero n hl.ne') hx0)⟩
  have hs := (hasDerivAt_iff_tendsto_slope.mp hg).comp ht
  have he : g x / x = a := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hs
    refine Eventually.of_forall fun n => ?_
    rw [Function.comp_apply, slope_def_field, hi, h0, sub_zero, sub_zero]
    exact (mul_div_mul_left _ _ (pow_ne_zero n hl.ne')).symm
  exact (div_eq_iff hx0).mp he

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Liouville reduction on a complex affine fiber. -/
theorem equal_on_fiber {a : E →L[ℂ] ℂ} {U : E → ℂ} {s : ℂ} {C : ℝ}
    (hd : ∀ w, (a w + s).re < R → DifferentiableAt ℂ U w)
    (hb : ∀ w, (a w + s).re < R → ‖U w‖ ≤ C)
    {x y : E} (hx : (a x + s).re < R) (hy : a y = a x) : U x = U y := by
  let l := fun t : ℂ => t • (y - x) + x
  have hl : ∀ t : ℂ, (a (l t) + s).re < R := fun t => by
    simpa [l, map_smul, hy] using hx
  have hhol : Differentiable ℂ (U ∘ l) := fun t =>
    (hd _ (hl t)).comp t (((differentiable_id.smul_const (y - x)).add_const x) t)
  have hbd : IsBounded (range (U ∘ l)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb _ (hl t)
  simpa [l] using hhol.apply_eq_apply_of_bounded hbd 0 1

/-- The half-space version of the analytic tube conclusion. For each
nonzero parameter choose `s i` with `exp (s i) = tᵢ`. The hypotheses are
holomorphicity of the glued lifts and their Taylor bounds on
`|tᵢ exp(a w)| < exp R`. Constants can depend on both order and parameter.
The resulting analytic germ and its inverse are independent of the parameter. -/
theorem halfspace_chart {ι : Type*} [Nonempty ι] {a : E →L[ℂ] ℂ}
    {G : ι → E → ℂ} {s : ι → ℂ} (ha : a ≠ 0)
    (hd : ∀ i w, (a w + s i).re < R → DifferentiableAt ℂ (G i) w)
    (he : ∀ i (n : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ w, (a w + s i).re < R →
      ‖G i w - ∑ j ∈ Finset.range n, c j * (Complex.exp (s i) * Complex.exp (a w)) ^ j‖ ≤
        C * ‖Complex.exp (s i) * Complex.exp (a w)‖ ^ n)
    (h₀ : c 0 = 0) (h₁ : c 1 ≠ 0) :
    ∃ H J : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp R)) ∧
      H 0 = 0 ∧ HasDerivAt H (c 1) 0 ∧
      (∀ i w, (a w + s i).re < R → G i w = H (Complex.exp (s i) * Complex.exp (a w))) ∧
      AnalyticAt ℂ J 0 ∧ (∀ᶠ u in 𝓝 0, J (H u) = u) ∧
      (∀ᶠ v in 𝓝 0, H (J v) = v) := by
  obtain ⟨v, hv⟩ : ∃ v, a v = 1 := by
    have hm : ∃ w, a w ≠ 0 := by
      by_contra! hm
      exact ha (ContinuousLinearMap.ext hm)
    obtain ⟨w, hw⟩ := hm
    exact ⟨(a w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  let L := fun i z => (z - s i) • v
  have hL (i : ι) (z : ℂ) : a (L i z) + s i = z := by
    simp [L, hv]
  let f := fun i => G i ∘ L i
  have hf (i : ι) : HasExpansion (f i) c R := by
    intro n
    obtain ⟨C, hC, h⟩ := he i n
    refine ⟨C, hC, fun z hz => ?_⟩
    have heq : Complex.exp (s i) * Complex.exp (a (L i z)) = Complex.exp z := by
      rw [← Complex.exp_add, add_comm, hL]
    simpa only [f, Function.comp_apply, heq, Complex.norm_exp] using
      h (L i z) (by rw [hL]; exact hz)
  have hdf (i : ι) (z : ℂ) (hz : z.re < R) : DifferentiableAt ℂ (f i) z :=
    (hd i (L i z) (by rw [hL]; exact hz)).comp z
      ((differentiableAt_id.sub_const (s i)).smul_const v)
  obtain ⟨H, J, hH, h0, hD, hF, hJ, hleft, hright⟩ := common_chart hf hdf h₀ h₁
  refine ⟨H, J, hH, h0, hD, ?_, hJ, hleft, hright⟩
  intro i w hw
  obtain ⟨C, _, hc⟩ := he i 0
  have hb : ∀ y, (a y + s i).re < R → ‖G i y‖ ≤ C := fun y hy => by simpa using hc y hy
  calc
    G i w = f i (a w + s i) := equal_on_fiber (hd i) hb hw
      (show a (L i (a w + s i)) = a w by simp [L, hv])
    _ = H (Complex.exp (a w + s i)) := hF i _ hw
    _ = _ := by rw [add_comm, Complex.exp_add]

/-- Local data on one thickening `V` of a fundamental domain.
The second argument of `f` is used only on the real axis. The overlap
law is exactly real linearized holonomy. The Taylor estimates are local
in that argument and uniform in the thickening, not estimates on a
half-plane. The bound `B` controls how much a change of lift can enlarge
the small tube variable. -/
structure PlaqueData (f : E → ℂ → ℂ) (a : E →L[ℂ] ℂ) (c : ℕ → ℂ)
    (Λ : AddSubgroup E) (V : Set E) (δ B : ℝ) : Prop where
  op : IsOpen V
  cover : ∀ w : E, ∃ γ : Λ, w - (γ : E) ∈ V
  real_periods : ∀ γ ∈ Λ, (Complex.exp (a γ)).im = 0
  control : ∀ x ∈ V, ‖Complex.exp (-(a x))‖ ≤ B
  holomorphic : ∀ x ∈ V, ∀ u : ℂ, u.im = 0 → ‖u‖ < δ →
    DifferentiableAt ℂ (fun y => f y u) x
  overlap : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ Λ → ∀ u : ℂ, u.im = 0 → ‖u‖ < δ →
    ‖u * Complex.exp (a (x - y))‖ < δ →
    f x u = f y (u * Complex.exp (a (x - y)))
  taylor : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ V, ∀ u : ℂ, u.im = 0 → ‖u‖ < δ →
    ‖f x u - ∑ j ∈ Finset.range n, c j * (u * Complex.exp (a x)) ^ j‖ ≤ C * ‖u‖ ^ n

/-- Lattice gluing and analytic normal form. For every small real
parameter the resulting local formula uses one and the same analytic
coordinate, including at zero. No regularity in a complex transverse
parameter is imposed. -/
theorem PlaqueData.tube {f : E → ℂ → ℂ} {a : E →L[ℂ] ℂ}
    {Λ : AddSubgroup E} {V : Set E} {δ B : ℝ}
    (h : PlaqueData f a c Λ V δ B) (ha : a ≠ 0) (h₀ : c 0 = 0) (h₁ : c 1 ≠ 0)
    (hB : 0 < B) (hr : B * Real.exp R ≤ δ) :
    ∃ H J : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp R)) ∧
      H 0 = 0 ∧ HasDerivAt H (c 1) 0 ∧
      (∀ x ∈ V, ∀ t : ℝ, ‖(t : ℂ) * Complex.exp (a x)‖ < Real.exp R →
        f x t = H (t * Complex.exp (a x))) ∧
      AnalyticAt ℂ J 0 ∧ (∀ᶠ u in 𝓝 0, J (H u) = u) ∧
      (∀ᶠ v in 𝓝 0, H (J v) = v) := by
  let T := {t : ℝ // t ≠ 0}
  letI : Nonempty T := ⟨⟨1, one_ne_zero⟩⟩
  let s : T → ℂ := fun t => Complex.log (t.val : ℂ)
  have hs (t : T) : Complex.exp (s t) = (t.val : ℂ) :=
    Complex.exp_log (Complex.ofReal_ne_zero.mpr t.property)
  let A := fun (t : T) (γ : Λ) => Complex.exp (s t) * Complex.exp (a γ)
  let U := fun (t : T) w => Complex.exp (s t) * Complex.exp (a w)
  have hA (t : T) (γ : Λ) : (A t γ).im = 0 := by
    simp [A, hs, h.real_periods _ γ.property]
  have hU (t : T) (w : E) (γ : Λ) :
      A t γ * Complex.exp (a (w - (γ : E))) = U t w := by
    unfold A U
    rw [mul_assoc, ← Complex.exp_add, map_sub, add_sub_cancel]
  have hUb (t : T) (w : E) : ‖U t w‖ = Real.exp (a w + s t).re := by
    unfold U
    rw [← Complex.exp_add, add_comm, Complex.norm_exp]
  have hsize (t : T) (w : E) (γ : Λ) (hγ : w - (γ : E) ∈ V) :
      ‖A t γ‖ ≤ B * ‖U t w‖ := by
    have he : Complex.exp (-(a (w - (γ : E)))) * U t w = A t γ := by
      rw [← hU t w γ, mul_comm, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]
    exact he ▸ ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (h.control _ hγ) (norm_nonneg (U t w))))
  have hsmall (t : T) (w : E) (hw : (a w + s t).re < R) (γ : Λ)
      (hγ : w - (γ : E) ∈ V) : ‖A t γ‖ < δ := by
    apply (hsize t w γ hγ).trans_lt
    rw [hUb]
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hw) hB).trans_le hr
  choose r hrV using h.cover
  let G := fun t w => f (w - (r w : E)) (A t (r w))
  have hG (t : T) (w : E) (hw : (a w + s t).re < R) (γ : Λ)
      (hγ : w - (γ : E) ∈ V) : G t w = f (w - (γ : E)) (A t γ) := by
    have hsub : w - (r w : E) - (w - (γ : E)) = (γ : E) - (r w : E) := by abel
    have htr : A t (r w) * Complex.exp (a (w - (r w : E) - (w - (γ : E)))) =
        A t γ := by
      rw [hsub]
      exact hU t (γ : E) (r w)
    have hmem : w - (r w : E) - (w - (γ : E)) ∈ Λ :=
      hsub.symm ▸ Λ.sub_mem γ.property (r w).property
    have he := h.overlap _ (hrV w) _ hγ hmem _ (hA t (r w))
      (hsmall t w hw _ (hrV w)) (by rw [htr]; exact hsmall t w hw _ hγ)
    rw [htr] at he
    exact he
  have hd (t : T) (w : E) (hw : (a w + s t).re < R) : DifferentiableAt ℂ (G t) w := by
    have hd₀ := h.holomorphic _ (hrV w) _ (hA t _) (hsmall t w hw _ (hrV w))
    apply (hd₀.comp w (differentiableAt_id.sub_const (r w : E))).congr_of_eventuallyEq
    have hu : ∀ᶠ y in 𝓝 w, (a y + s t).re < R :=
      (Complex.continuous_re.comp (a.continuous.add continuous_const)).continuousAt
        |>.eventually (gt_mem_nhds hw)
    have hv : ∀ᶠ y in 𝓝 w, y - (r w : E) ∈ V :=
      (continuous_id.sub continuous_const).continuousAt.eventually (h.op.mem_nhds (hrV w))
    filter_upwards [hu, hv] with y hy hy'
    exact hG t y hy (r w) hy'
  have he (t : T) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, (a w + s t).re < R →
      ‖G t w - ∑ j ∈ Finset.range n, c j * U t w ^ j‖ ≤ C * ‖U t w‖ ^ n := by
    obtain ⟨C, hC, hc⟩ := h.taylor n
    refine ⟨C * B ^ n, mul_nonneg hC (pow_nonneg hB.le n), fun w hw => ?_⟩
    have hloc := hc _ (hrV w) _ (hA t _) (hsmall t w hw _ (hrV w))
    rw [hU] at hloc
    rw [mul_assoc, ← mul_pow]
    exact hloc.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hsize t w _ (hrV w)) n) hC)
  obtain ⟨H, J, hH, h0, hD, hF, hJ, hL, hR⟩ := halfspace_chart ha hd he h₀ h₁
  refine ⟨H, J, hH, h0, hD, ?_, hJ, hL, hR⟩
  intro x hx t ht
  by_cases ht0 : t = 0
  · subst t
    obtain ⟨C, _, hc⟩ := h.taylor 1
    have hδ := lt_of_lt_of_le (mul_pos hB (Real.exp_pos R)) hr
    have hz := hc _ hx 0 (by simp) (by simpa using hδ)
    simpa [h₀, h0] using hz
  · let u : T := ⟨t, ht0⟩
    have hsu : Complex.exp (s u) = (t : ℂ) := hs u
    have hxu : (a x + s u).re < R := by
      rw [← Real.exp_lt_exp, ← hUb]
      simpa [U, hsu] using ht
    have hfx := hG u x hxu 0 (by simpa using hx)
    have hfa := hF u x hxu
    rw [hfx] at hfa
    simpa [A, hsu] using hfa

end HalfSpace
end Levi.Tube
