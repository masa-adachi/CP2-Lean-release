import Levi.PencilComparison
import Levi.PencilResidue
import Levi.FlatGradient
import Levi.Barrier

/-!
# Changes of topology in a pencil of transverse curves

Sections 8–9 of *Hyperbolic cone metrics and the Baum–Bott sum on a pencil
of lines*. The two barriers live in the first-integral plane. Both are
unchanged by reflection, so the estimates apply to both sides of a cut.

`BoundaryPiece.uniform_estimate` proves (16) from the curvature equation
and boundary data. The gradient estimate uses the flat Euclidean bound
on ℂ³ by pulling a rescaled function back through one projection.
`ContactData.tendsto_B` determines the resulting limit in any regular frame.
-/

noncomputable section
namespace Levi.ConePencil

open Filter Topology Metric

/-- Height above or below the real diameter. -/
def height (v : ℂ) := |v.im|

/-- Sum of the two Poisson kernels based at the endpoints of the diameter. -/
def endKernels (R : ℝ) (v : ℂ) :=
  height v / ‖v - R‖ ^ 2 + height v / ‖v + R‖ ^ 2

/-- Correction to the half-plane log density on the half-disc. -/
def halfDiscLog (R : ℝ) (v : ℂ) :=
  Real.log (‖(R : ℂ) ^ 2 - v ^ 2‖ / (R ^ 2 - ‖v‖ ^ 2))

theorem height_le (v : ℂ) : height v ≤ ‖v‖ := Complex.abs_im_le_norm v

private theorem density_sq (R : ℝ) (v : ℂ) :
    ‖(R : ℂ) ^ 2 - v ^ 2‖ ^ 2 =
      (R ^ 2 - ‖v‖ ^ 2) ^ 2 + 4 * R ^ 2 * height v ^ 2 := by
  simp only [height, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Exact boundary value of the correction in the lower barrier. -/
theorem endKernels_arc {R : ℝ} {v : ℂ} (hv : ‖v‖ = R) (hy : 0 < height v) :
    endKernels R v = 1 / height v := by
  have hs : ‖v - R‖ ^ 2 + ‖v + R‖ ^ 2 = 4 * R ^ 2 := by
    have h : v.re * v.re + v.im * v.im = R ^ 2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hv]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hp : ‖v - R‖ ^ 2 * ‖v + R‖ ^ 2 = 4 * R ^ 2 * height v ^ 2 := by
    rw [← mul_pow, ← norm_mul, mul_comm (v - R), ← sq_sub_sq, norm_sub_rev, density_sq, hv]
    ring
  have hR : 0 < R := hv ▸ hy.trans_le (height_le v)
  have hne : ‖v - R‖ ^ 2 * ‖v + R‖ ^ 2 ≠ 0 := by rw [hp]; positivity
  have hm := left_ne_zero_of_mul hne
  have ha := right_ne_zero_of_mul hne
  unfold endKernels
  rw [div_add_div _ _ hm ha, mul_comm (‖v - R‖ ^ 2) (height v), ← mul_add, add_comm (‖v + R‖ ^ 2), hs, hp]
  field_simp; ring

theorem endKernels_inner {R : ℝ} {v : ℂ} (hR : 0 < R) (hv : ‖v‖ ≤ R / 2) :
    endKernels R v ≤ (8 / R ^ 2) * height v := by
  have h₀ : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have h₁ : R / 2 ≤ ‖v - R‖ := by
    have h := norm_sub_norm_le (R : ℂ) v
    rw [h₀,norm_sub_rev] at h
    linarith
  have h₂ : R / 2 ≤ ‖v + R‖ := by
    have h := norm_sub_norm_le (R : ℂ) (-v)
    rw [h₀,norm_neg,sub_neg_eq_add,add_comm] at h
    linarith
  have h (s : ℝ) (hs : R / 2 ≤ s) :
      height v / s ^ 2 ≤ (4 / R ^ 2) * height v := by
    calc
      _ ≤ height v / (R / 2) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hs 2)
      _ = _ := by field_simp; ring
  unfold endKernels
  exact (add_le_add (h _ h₁) (h _ h₂)).trans_eq (by ring)

/-- The upper correction is quadratic in the height on the smaller disc. -/
theorem halfDiscLog_inner {R : ℝ} {v : ℂ} (hR : 0 < R) (hv : ‖v‖ ≤ R / 2) :
    0 ≤ halfDiscLog R v ∧ halfDiscLog R v ≤ (8 / R ^ 2) * height v ^ 2 := by
  set D := R ^ 2 - ‖v‖ ^ 2
  set N := ‖(R : ℂ) ^ 2 - v ^ 2‖
  have hD : 3 * R ^ 2 ≤ 4 * D := by
    unfold D
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  have hD' : 0 < D := by nlinarith
  have hes : N ^ 2 = D ^ 2 + 4 * R ^ 2 * height v ^ 2 := density_sq R v
  have hN : D ≤ N := by
    nlinarith [show 0 ≤ N from norm_nonneg _, show 0 ≤ 4 * R ^ 2 * height v ^ 2 by positivity]
  have h₁ : 1 ≤ N / D := (one_le_div hD').mpr hN
  refine ⟨Real.log_nonneg h₁, (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)).trans ?_⟩
  have h₂ : R ^ 2 * R ^ 2 ≤ 2 * D ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hD 2]
  have h₃ : (N - D) * D ≤ 4 * R ^ 2 * height v ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (hD'.le.trans hN)]
  rw [div_sub_one hD'.ne', div_le_iff₀ hD']
  apply le_of_mul_le_mul_right _ hD'
  apply h₃.trans
  field_simp [show R ≠ 0 from hR.ne']
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (height v))]

/-- The analytic inputs are the two pointwise comparisons on the local
proper piece. The constants do not depend on the number of components. -/
def Compared (R C : ℝ) (v : ℂ) (u : ℝ) : Prop :=
  -Real.log (2 * height v) - C * endKernels R v ≤ u ∧
    u ≤ -Real.log (2 * height v) + halfDiscLog R v

def boundaryConstant (R C : ℝ) := 8 * (C + R) / R ^ 2

/-- Equation (16), including the uniform constant. -/
theorem equation_16 {R C u : ℝ} {v : ℂ} (hR : 0 < R) (hC : 0 ≤ C)
    (hv : ‖v‖ ≤ R / 2) (h : Compared R C v u) :
    |u + Real.log (2 * height v)| ≤ boundaryConstant R C * height v := by
  have hy : 0 ≤ height v := abs_nonneg _
  have he := mul_le_mul_of_nonneg_left (endKernels_inner hR hv) hC
  have hl := (halfDiscLog_inner hR hv).2
  have hs : (8 / R ^ 2) * height v ^ 2 ≤ (8 / R ^ 2) * (R * height v) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith [height_le v]) (by positivity)
  have eq : boundaryConstant R C * height v =
      C * ((8 / R ^ 2) * height v) + (8 / R ^ 2) * (R * height v) := by
    unfold boundaryConstant
    ring
  rw [eq]
  exact abs_le.mpr ⟨by linarith [h.1, show 0 ≤ (8 / R ^ 2) * (R * height v) by positivity],
    by linarith [h.2, show 0 ≤ C * ((8 / R ^ 2) * height v) by positivity]⟩

/-- Radius used to rescale the contact in the coordinates of (14). -/
def contactRadius (q : ℂ) := Real.sqrt (height q) / 2

theorem contactRadius_sq (q : ℂ) : 4 * contactRadius q ^ 2 = height q := by
  unfold contactRadius
  rw [div_pow, Real.sq_sqrt (show 0 ≤ height q from abs_nonneg _)]
  ring

/-- The local piece stays on one side of the diameter and remains in
the smaller disc. The estimate is uniform in the argument of `q`. -/
theorem contact_disc {R : ℝ} {q ξ : ℂ} (hq : ‖q‖ ≤ R / 4)
    (hξ : ‖ξ‖ ≤ contactRadius q) :
    ‖q + ξ ^ 2‖ ≤ R / 2 ∧ height q / 2 ≤ height (q + ξ ^ 2) ∧
      height (q + ξ ^ 2) ≤ 2 * height q := by
  have hs : ‖ξ ^ 2‖ ≤ height q / 4 := by
    rw [norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hξ 2,contactRadius_sq q]
  have hy := height_le q
  have h₀ : 0 ≤ height q := abs_nonneg _
  refine ⟨by linarith [norm_add_le q (ξ ^ 2)], ?_, ?_⟩
  · have h₁ : height q ≤ height (q + ξ ^ 2) + height (ξ ^ 2) := by
      have h₃ := abs_sub (q.im + (ξ ^ 2).im) (ξ ^ 2).im
      rw [add_sub_cancel_right] at h₃
      simpa only [height,Complex.add_im] using h₃
    linarith [height_le (ξ ^ 2)]
  · have h₂ : height (q + ξ ^ 2) ≤ height q + height (ξ ^ 2) := by
      simpa only [height,Complex.add_im] using abs_add_le q.im (ξ ^ 2).im
    linarith [height_le (ξ ^ 2)]

/-- The logarithmic correction regularized by the first integral. -/
def contactError (q : ℂ) (u : ℂ → ℝ) (ξ : ℂ) :=
  u ξ + Real.log (2 * height (q + ξ ^ 2))

theorem contactError_fderiv {q : ℂ} {u : ℂ → ℝ} (hq : 0 < height q)
    (hu : DifferentiableAt ℝ u 0) :
    fderiv ℝ (contactError q u) 0 = fderiv ℝ u 0 := by
  have hd : HasFDerivAt (fun ξ : ℂ => q + ξ ^ 2) (0 : ℂ →L[ℝ] ℂ) 0 := by
    have he : HasDerivAt (fun ξ : ℂ => q + ξ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).pow 2).const_add q
    convert he.hasFDerivAt.restrictScalars ℝ using 1
    ext z
    simp
  have hm : HasFDerivAt (fun ξ : ℂ => 2 * (q + ξ ^ 2).im) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using ((Complex.imCLM.hasFDerivAt.comp 0 hd).const_mul 2)
  have hn : 2 * (q + (0 : ℂ) ^ 2).im ≠ 0 := by
    simpa using (abs_pos.mp hq)
  have he : (fun ξ : ℂ => Real.log (2 * (q + ξ ^ 2).im)) =
      (fun ξ : ℂ => Real.log (2 * height (q + ξ ^ 2))) := by
    funext ξ
    rw [← Real.log_abs,abs_mul,abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rfl
  have h := (hm.log hn)
  rw [he] at h
  simpa only [contactError, smul_zero,add_zero] using (hu.hasFDerivAt.add h).fderiv

/-- Uniform bound for the rescaled source at, and near, a contact.
The zero of the cone metric supplies a factor of `‖ξ‖²`. -/
theorem contact_bounds {q ξ : ℂ} {R C u : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hq : ‖q‖ ≤ R / 4) (hy : 0 < height q)
    (hs : 2 * boundaryConstant R C * height q ≤ 1 / 4)
    (hξ : ‖ξ‖ ≤ contactRadius q) (hc : Compared R C (q + ξ ^ 2) u) :
    let F := u + Real.log (2 * height (q + ξ ^ 2))
    |F| ≤ 8 * boundaryConstant R C * contactRadius q ^ 2 ∧
    |‖2 * ξ‖ ^ 2 * (Real.exp (2 * F) - 1) / height (q + ξ ^ 2) ^ 2| ≤
      8 * boundaryConstant R C := by
  obtain ⟨hD,hl,hr⟩ := contact_disc hq hξ
  have hk : 0 < boundaryConstant R C := by unfold boundaryConstant; positivity
  set y := height (q + ξ ^ 2)
  have hp : 0 < y := (half_pos hy).trans_le hl
  have hw : ‖2 * ξ‖ ^ 2 ≤ 2 * y := by
    rw [norm_mul,Complex.norm_ofNat,mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hξ 2,contactRadius_sq q]
  have hf := equation_16 hR hC hD hc
  have ht := hf.trans (mul_le_mul_of_nonneg_left hr hk.le)
  have hb := Levi.Barrier.exp_small (ht.trans (by linarith : boundaryConstant R C * (2 * height q) ≤ 1 / 4))
  refine ⟨ht.trans_eq (by rw [← contactRadius_sq q]; ring), ?_⟩
  rw [abs_div, abs_of_pos (sq_pos_of_pos hp), abs_mul,abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (sq_pos_of_pos hp)]
  exact (mul_le_mul hw (hb.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

open Levi.Transverse
open scoped ContDiff

/-- Wirtinger derivative of a real-valued log density at the contact. -/
def contactDerivative (u : ℂ → ℝ) : ℂ :=
  ((fderiv ℝ u 0 1 : ℂ) - Complex.I * (fderiv ℝ u 0 Complex.I : ℂ)) / 2

private theorem contactDerivative_norm (u : ℂ → ℝ) :
    ‖contactDerivative u‖ ≤ ‖fderiv ℝ u 0‖ := by
  unfold contactDerivative
  rw [norm_div,Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  have h := (fderiv ℝ u 0).le_opNorm (1 : ℂ)
  have h' := (fderiv ℝ u 0).le_opNorm Complex.I
  rw [norm_one, mul_one] at h
  rw [Complex.norm_I,mul_one] at h'
  linarith

/-- Local comparison and the curvature equation on the contact disc. -/
structure ContactMetric (R C : ℝ) (q : ℂ) (u : ℂ → ℝ) : Prop where
  transverse : 0 < height q
  near : ‖q‖ ≤ R / 4
  smooth : ∀ ξ : ℂ, ‖ξ‖ < contactRadius q → ContDiffAt ℝ ∞ u ξ
  compared : ∀ ξ : ℂ, ‖ξ‖ < contactRadius q → Compared R C (q + ξ ^ 2) (u ξ)
  equation : ∀ ξ : ℂ, ‖ξ‖ < contactRadius q →
    planarLap u ξ = 4 * ‖2 * ξ‖ ^ 2 * Real.exp (2 * u ξ)

def logHeight (v : ℂ) := Real.log (2 * height v)

private theorem logHeight_eq :
    logHeight = fun v : ℂ => Real.log (2 * v.im) := by
  funext v
  rw [← Real.log_abs (2 * v.im), abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rfl

theorem logHeight_smooth {v : ℂ} (hv : 0 < height v) :
    ContDiffAt ℝ ∞ logHeight v := by
  rw [logHeight_eq]
  exact (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).log
    (mul_ne_zero (by norm_num) (abs_pos.mp hv))

theorem logHeight_lap {v : ℂ} (hv : 0 < height v) :
    planarLap logHeight v = -(height v ^ 2)⁻¹ := by
  have hn : v.im ≠ 0 := abs_pos.mp hv
  have he (a : ℂ) : (fun w => fderiv ℝ logHeight w a) =ᶠ[𝓝 v]
      fun w : ℂ => w.im⁻¹ * a.im := by
    filter_upwards [Complex.imCLM.continuous.continuousAt.eventually_ne hn] with w hw
    have hd := ((Complex.imCLM.hasFDerivAt (x := w)).const_mul 2).log
      (mul_ne_zero (by norm_num) hw)
    rw [logHeight_eq]
    change fderiv ℝ (fun z => Real.log (2 * Complex.imCLM z)) w a = _
    rw [hd.fderiv]
    simp; ring
  have hd := (hasFDerivAt_inv hn).comp v Complex.imCLM.hasFDerivAt
  unfold planarLap
  rw [(he 1).fderiv_eq, (he Complex.I).fderiv_eq, Complex.one_im, Complex.I_im]
  simp [height]
  simpa [Function.comp_def] using DFunLike.congr_fun hd.fderiv Complex.I

private theorem contact_source {y a u : ℝ} (hy : 0 < y) :
    4 * a * Real.exp (2 * u) + a * (-(y^2)⁻¹) =
    a * (Real.exp (2 * (u + Real.log (2*y))) - 1) / y ^ 2 := by
  rw [mul_add,Real.exp_add, two_mul (Real.log _), Real.exp_add,
    Real.exp_log (by positivity : 0 < 2 * y)]
  field_simp
  ring

private theorem lap_add {f g : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    planarLap (fun z => f z + g z) x = planarLap f x + planarLap g x := by
  have h := planarLap_sub (hf.add hg) hg
  simp only [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

private theorem error_equation {R C : ℝ} {q ξ : ℂ} {u : ℂ → ℝ}
    (h : ContactMetric R C q u) (hξ : ‖ξ‖ < contactRadius q) :
    ContDiffAt ℝ ∞ (contactError q u) ξ ∧
    planarLap (contactError q u) ξ =
      ‖2 * ξ‖ ^ 2 * (Real.exp (2 * contactError q u ξ) - 1) / height (q + ξ ^ 2) ^ 2 := by
  let v : ℂ → ℂ := fun z => q + z ^ 2
  have hv : AnalyticAt ℂ v ξ := analyticAt_const.add (analyticAt_id.pow 2)
  have hd : HasDerivAt v (2 * ξ) ξ := by
    simpa [v] using ((hasDerivAt_id' ξ).pow 2).const_add q
  have hy : 0 < height (v ξ) := (half_pos h.transverse).trans_le
    (contact_disc h.near hξ.le).2.1
  have hl := logHeight_smooth hy
  have hg : ContDiffAt ℝ ∞ (logHeight ∘ v) ξ :=
    hl.comp ξ (hv.contDiffAt.restrict_scalars ℝ)
  have hu := h.smooth ξ hξ
  refine ⟨hu.add hg, ?_⟩
  change planarLap (fun z => u z + (logHeight ∘ v) z) ξ = _
  rw [lap_add hu hg,h.equation ξ hξ,Levi.CP2.ConeMetric.lap_comp (hl.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    hv,hd.deriv,logHeight_lap hy]
  exact contact_source hy

private def PlanarEstimate (L : ℝ) : Prop :=
  ∀ {r M : ℝ} {f : ℂ → ℝ}, 0 < r → 0 ≤ M →
    (∀ z : ℂ, ‖z‖ < r → ContDiffAt ℝ ∞ f z ∧ |f z| ≤ M * r ^ 2 ∧ |planarLap f z| ≤ M) →
    ‖fderiv ℝ f 0‖ ≤ L * M * r

private theorem contact_derivative_bound {L : ℝ}
    (est : PlanarEstimate L) {R C : ℝ} {q : ℂ} {u : ℂ → ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (h : ContactMetric R C q u)
    (hs : 2 * boundaryConstant R C * height q ≤ 1 / 4) :
    ‖contactDerivative u‖ ≤ L * (8 * boundaryConstant R C) * contactRadius q := by
  have hr : 0 < contactRadius q := half_pos (Real.sqrt_pos.mpr h.transverse)
  have hu := (h.smooth 0 (by simpa using hr)).differentiableAt (by simp)
  apply (contactDerivative_norm u).trans
  rw [← contactError_fderiv h.transverse hu]
  apply est hr (by unfold boundaryConstant; positivity)
  intro z hz
  obtain ⟨hsmooth,hLap⟩ := error_equation h hz
  rw [hLap]
  exact ⟨hsmooth,contact_bounds hR hC h.near h.transverse hs hz.le (h.compared z hz)⟩

private theorem derivative_limit {L : ℝ}
    (est : PlanarEstimate L) {ι : Type*} {l : Filter ι} {R C : ℝ}
    {q : ι → ℂ} {u : ι → ℂ → ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (h : ∀ᶠ i in l, ContactMetric R C (q i) (u i))
    (ht : Tendsto (fun i => height (q i)) l (𝓝 0)) :
    Tendsto (fun i => contactDerivative (u i)) l (𝓝 0) := by
  have hs : Tendsto (fun i => 2 * boundaryConstant R C * height (q i)) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (2 * boundaryConstant R C)
  have hr : Tendsto (fun i => contactRadius (q i)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_div] using ht.sqrt.div_const 2
  have hb : Tendsto (fun i => L * (8 * boundaryConstant R C) * contactRadius (q i)) l
      (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul (L * (8 * boundaryConstant R C))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [h,hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with i hi hi'
  exact contact_derivative_bound est hR hC hi hi'.le

open Levi.CP2 Levi.CP2.ConeMetric

private def scaleProj (r : ℝ) : Vec →L[ℂ] ℂ :=
  (r : ℂ) • (ContinuousLinearMap.proj (0 : Fin 3) : Vec →L[ℂ] ℂ)

private theorem lap_scaleProj {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {z : Vec}
    (hf : ContDiffAt ℝ ∞ f (scaleProj r z)) :
    flatLap (f ∘ scaleProj r) z = r ^ 2 * planarLap f (scaleProj r z) := by
  have he (j : Fin 3) :
      planarLap ((f ∘ scaleProj r) ∘ axis z j) 0 =
        ‖scaleProj r (Pi.single j 1)‖ ^ 2 * planarLap f (scaleProj r z) := by
    have hd := (scaleProj r).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (axis_deriv z j 0)
    have ha := ((scaleProj r).analyticAt _).comp (axis_analytic z j 0)
    have hs : ContDiffAt ℝ 2 f ((scaleProj r ∘ axis z j) 0) := by
      rw [Function.comp_apply,axis_zero]
      exact hf.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    rw [Function.comp_assoc,lap_comp hs ha,hd.deriv,Function.comp_apply,axis_zero]
  rw [flatLap,Fin.sum_univ_three,he,he,he]
  simp [scaleProj,Pi.single_apply,Complex.norm_real,abs_of_pos hr]

private theorem planar_estimate (hg : GradientBound) : ∃ L : ℝ, 0 < L ∧ PlanarEstimate L := by
  obtain ⟨L,hL,hb⟩ := hg 1 zero_lt_one
  refine ⟨L,hL,?_⟩
  intro r M f hr hM hf
  have hd := ((scaleProj r).hasFDerivAt (x := 0)).restrictScalars ℝ
  have hG : ‖fderiv ℝ (f ∘ scaleProj r) 0‖ ≤ L * (M * r ^ 2) := by
    apply hb _ _ _ (by positivity)
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have hz' : ‖scaleProj r z‖ < r := by
      change ‖(r : ℂ) * z 0‖ < r
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr ((norm_le_pi_norm z 0).trans_lt hz)
    obtain ⟨hs,hu,hl⟩ := hf _ hz'
    refine ⟨hs.comp z ((scaleProj r).contDiff.contDiffAt.restrict_scalars ℝ),hu,?_⟩
    rw [lap_scaleProj hr hs,abs_mul, abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  have h₀ : DifferentiableAt ℝ f (scaleProj r 0) := by
    rw [map_zero]
    exact (hf _ (by simpa using hr)).1.differentiableAt (by simp)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := (fderiv ℝ (f ∘ scaleProj r) 0).le_of_opNorm_le hG
    (Pi.single 0 v : Vec)
  rw [(h₀.hasFDerivAt.comp 0 hd).fderiv,map_zero,ContinuousLinearMap.comp_apply,
    Pi.norm_single] at h
  have hs : ((scaleProj r).restrictScalars ℝ) (Pi.single 0 v) = r • v := by
    simp [scaleProj,Complex.real_smul]
  rw [hs,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hr

/-- The order of decay at a critical point in the chart of (14). -/
theorem contact_gradient :
    ∃ L : ℝ, 0 < L ∧ ∀ {R C : ℝ} {q : ℂ} {u : ℂ → ℝ}, 0 < R → 0 ≤ C →
      ContactMetric R C q u → 2 * boundaryConstant R C * height q ≤ 1 / 4 →
      ‖contactDerivative u‖ ≤ L * (8 * boundaryConstant R C) * contactRadius q := by
  obtain ⟨L,hL,est⟩ := planar_estimate flat_gradient
  exact ⟨L,hL,fun hR hC h hs => contact_derivative_bound est hR hC h hs⟩

/-- Upper comparison log density on the half-disc. -/
def upperBarrier (R : ℝ) (v : ℂ) := -Real.log (2 * height v) + halfDiscLog R v

/-- Lower comparison obtained by subtracting a harmonic function. -/
def lowerBarrier (R C : ℝ) (v : ℂ) :=
  -Real.log (2 * height v) - C * endKernels R v

private def halfPlaneMap (R : ℝ) (v : ℂ) := v + (R : ℂ) ^ 2 * v⁻¹

private theorem halfPlaneMap_hol {R : ℝ} {v : ℂ} (hv : v ≠ 0) :
    AnalyticAt ℂ (halfPlaneMap R) v :=
  analyticAt_id.add (analyticAt_const.mul (analyticAt_id.inv hv))

private theorem halfPlaneMap_deriv {R : ℝ} {v : ℂ} (hv : v ≠ 0) :
    deriv (halfPlaneMap R) v = (v ^ 2 - (R : ℂ) ^ 2) / v ^ 2 := by
  have hd := (hasDerivAt_id' v).add ((hasDerivAt_inv hv).const_mul ((R : ℂ) ^ 2))
  unfold halfPlaneMap
  rw [hd.deriv]
  field_simp
  ring

private theorem halfPlaneMap_log {R : ℝ} {v : ℂ} (hy : 0 < height v) (hr : ‖v‖ < R) :
    0 < height (halfPlaneMap R v) ∧ deriv (halfPlaneMap R) v ≠ 0 ∧
    upperBarrier R v = Real.log ‖deriv (halfPlaneMap R) v‖ - logHeight (halfPlaneMap R v) := by
  have hp := hy.trans_le (height_le v)
  have hv := norm_pos_iff.mp hp
  have hd : 0 < R ^ 2 - ‖v‖ ^ 2 := by nlinarith
  have hn : 0 < ‖(R : ℂ) ^ 2 - v ^ 2‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    have he := density_sq R v
    rw [← h] at he
    nlinarith [sq_pos_of_pos hd,show 0 ≤ 4 * R ^ 2 * height v ^ 2 by positivity]
  have he : height (halfPlaneMap R v) = (R ^ 2 - ‖v‖ ^ 2) * height v / ‖v‖ ^ 2 := by
    have hi : (halfPlaneMap R v).im = -((R ^ 2 - ‖v‖ ^ 2) * v.im / ‖v‖ ^ 2) := by
      rw [halfPlaneMap,← Complex.ofReal_pow,Complex.add_im,Complex.im_ofReal_mul,
        Complex.inv_im,← Complex.sq_norm]
      field_simp
      ring
    rw [height,hi,abs_neg,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (sq_pos_of_pos hp)]
    rfl
  have he' : ‖deriv (halfPlaneMap R) v‖ = ‖(R : ℂ) ^ 2 - v ^ 2‖ / ‖v‖ ^ 2 := by
    rw [halfPlaneMap_deriv hv,norm_div,norm_pow,norm_sub_rev]
  refine ⟨by rw [he]; positivity, norm_pos_iff.mp (by rw [he']; positivity), ?_⟩
  rw [upperBarrier,halfDiscLog,logHeight,he,he',
    show 2 * ((R ^ 2 - ‖v‖ ^ 2) * height v / ‖v‖ ^ 2) =
      (R ^ 2 - ‖v‖ ^ 2) * (2 * height v) / ‖v‖ ^ 2 by ring,
    Real.log_div hn.ne' hd.ne', Real.log_div hn.ne' (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul hd.ne' (by positivity)]
  ring

private theorem upper_equation {R : ℝ} {v : ℂ}
    (hy : 0 < height v) (hr : ‖v‖ < R) :
    ContDiffAt ℝ ∞ (upperBarrier R) v ∧
    planarLap (upperBarrier R) v = 4 * Real.exp (2 * upperBarrier R v) := by
  let g := halfPlaneMap R
  have hg : AnalyticAt ℂ g v := halfPlaneMap_hol (norm_pos_iff.mp (hy.trans_le (height_le _)))
  obtain ⟨h₀,h₁,h₂⟩ := halfPlaneMap_log hy hr
  have he : upperBarrier R =ᶠ[𝓝 v]
      (fun z => Real.log ‖deriv g z‖ - (logHeight ∘ g) z) := by
    have ht : Continuous height := Complex.continuous_im.abs
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hy),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with z hz hz'
    exact (halfPlaneMap_log hz hz').2.2
  have hn : ContDiffAt ℝ ∞ (fun z => Real.log ‖deriv g z‖) v :=
    ((hg.deriv.contDiffAt.restrict_scalars ℝ).norm ℂ h₁).log (norm_ne_zero_iff.mpr h₁)
  have hl := logHeight_smooth h₀
  have hm : ContDiffAt ℝ ∞ (logHeight ∘ g) v := hl.comp v (hg.contDiffAt.restrict_scalars ℝ)
  refine ⟨(hn.sub hm).congr_of_eventuallyEq he, ?_⟩
  rw [planarLap_congr he, planarLap_sub hn hm, planarLap_log_norm hg.deriv h₁,
    Levi.CP2.ConeMetric.lap_comp (hl.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hg,logHeight_lap h₀,
    h₂,logHeight,two_mul, Real.exp_add, Real.exp_sub, Real.exp_log (norm_pos_iff.mpr h₁),
    Real.exp_log (by positivity)]
  field_simp
  ring

private theorem kernel_harmonic {v : ℂ} (hy : 0 < height v) (R C : ℝ) :
    ContDiffAt ℝ ∞ (fun z => C * endKernels R z) v ∧
    planarLap (fun z => C * endKernels R z) v = 0 := by
  have hs : ∃ c : ℝ, ∀ᶠ z in 𝓝 v, height z = c * z.im := by
    rcases lt_or_gt_of_ne (abs_pos.mp hy) with h | h
    · refine ⟨-1, ?_⟩
      filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with z hz
      rw [height,abs_of_neg hz,neg_one_mul]
    · refine ⟨1, ?_⟩
      filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)] with z hz
      rw [height,abs_of_pos hz,one_mul]
  obtain ⟨c,hc⟩ := hs
  let g := fun z : ℂ => ((C * c : ℝ) : ℂ) *
    (Complex.I * ((z - R)⁻¹ + (z + R)⁻¹))
  have he : (fun z => C * endKernels R z) =ᶠ[𝓝 v] (fun z => (g z).re) := by
    filter_upwards [hc] with z hz
    simp only [g,Complex.re_ofReal_mul,Complex.I_mul_re,Complex.add_im,Complex.inv_im,
      Complex.sub_im,Complex.ofReal_im,sub_zero,add_zero,← Complex.sq_norm,endKernels,hz]
    ring
  have hm : v - R ≠ 0 := by
    intro hh
    exact (abs_pos.mp hy) (by simpa using congrArg Complex.im hh)
  have hp : v + R ≠ 0 := by
    intro hh
    exact (abs_pos.mp hy) (by simpa using congrArg Complex.im hh)
  have hg : AnalyticAt ℂ g v :=
    analyticAt_const.mul (analyticAt_const.mul
      (((analyticAt_id.sub analyticAt_const).inv hm).add
        ((analyticAt_id.add analyticAt_const).inv hp)))
  have hsm : ContDiffAt ℝ ∞ (fun z => (g z).re) v :=
    Complex.reCLM.contDiff.contDiffAt.comp v (hg.contDiffAt.restrict_scalars ℝ)
  exact ⟨hsm.congr_of_eventuallyEq he,(planarLap_congr he).trans (planarLap_re hg)⟩

private theorem lower_equation {C : ℝ} (hC : 0 ≤ C) {v : ℂ} (hy : 0 < height v)
    (R : ℝ) : ContDiffAt ℝ ∞ (lowerBarrier R C) v ∧
    4 * Real.exp (2 * lowerBarrier R C v) ≤ planarLap (lowerBarrier R C) v := by
  have hs := logHeight_smooth hy
  obtain ⟨hm,he⟩ := kernel_harmonic hy R C
  have hl : lowerBarrier R C = fun z => (0 - logHeight z) - C * endKernels R z := by
    funext z
    rw [zero_sub]; rfl
  rw [hl]
  refine ⟨(contDiffAt_const.sub hs).sub hm, ?_⟩
  rw [planarLap_sub (contDiffAt_const.sub hs) hm,he,planarLap_sub contDiffAt_const hs,
    logHeight_lap hy,show planarLap (fun _ => 0) v = 0 by simp [planarLap]]
  have hn : 0 ≤ C * endKernels R v := by unfold endKernels; positivity
  calc
    _ ≤ 4 * Real.exp (2 * (0 - logHeight v)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hn) (by norm_num))) (by norm_num)
    _ = _ := by
      rw [zero_sub, mul_neg,Real.exp_neg, two_mul, Real.exp_add,logHeight,
        Real.exp_log (by positivity)]
      field_simp
      ring

/-- Data of one local proper piece in §§8–9. No restriction on the
critical points of `v` in the interior is imposed. `M` is the uniform
lower-bound constant for `u` on the semicircle, while the convergence
on the diameter need only hold for the individual piece. -/
structure BoundaryPiece (D : Set ℂ) (v : ℂ → ℂ) (u : ℂ → ℝ) (R M : ℝ) : Prop where
  radius : 0 < R
  bound : 0 ≤ M
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  image : ∀ z ∈ D, 0 < height (v z) ∧ ‖v z‖ < R
  hol : ∀ z ∈ D, AnalyticAt ℂ v z
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ u z
  equation : ∀ z ∈ D, planarLap u z = 4 * ‖deriv v z‖ ^ 2 * Real.exp (2 * u z)
  boundary : ∀ p ∈ frontier D,
    (height (v p) = 0 ∧ Tendsto (fun z => u z + Real.log (2 * height (v z))) (𝓝[D] p) (𝓝 0)) ∨
    (0 < height (v p) ∧ ‖v p‖ = R ∧ ContinuousWithinAt v D p ∧ ContinuousWithinAt u D p ∧
      -M ≤ u p)

/-- Multiplying by the height makes the logarithmic singularity bounded. -/
private theorem lower_arc {R M : ℝ} {z : ℂ} (hM : 0 ≤ M)
    (hy : 0 < height z) (hz : ‖z‖ = R) :
    lowerBarrier R (M * R + 1 / 2) z ≤ -M := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (2 * height z)⁻¹ by positivity)
  rw [Real.log_inv] at he
  rw [lowerBarrier,endKernels_arc hz hy,mul_one_div]
  apply (sub_le_sub he (le_refl ((M * R + 1 / 2) / height z))).trans
  have hh : height z ≤ R := (height_le z).trans_eq hz
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hM]

private theorem lower_continuous {R C : ℝ} {z : ℂ} (hy : 0 < height z) :
    ContinuousAt (lowerBarrier R C) z := by
  have ht : Continuous height := Complex.continuous_im.abs
  have hm : z - R ≠ 0 := by
    intro hh
    exact (abs_pos.mp hy) (by simpa using congrArg Complex.im hh)
  have hp : z + R ≠ 0 := by
    intro hh
    exact (abs_pos.mp hy) (by simpa using congrArg Complex.im hh)
  have h₁ : ContinuousAt (fun w : ℂ => ‖w - R‖ ^ 2) z :=
    (continuousAt_id.sub continuousAt_const).norm.pow 2
  have h₂ : ContinuousAt (fun w : ℂ => ‖w + R‖ ^ 2) z :=
    (continuousAt_id.add continuousAt_const).norm.pow 2
  exact (logHeight_smooth hy).continuousAt.neg.sub
    (continuousAt_const.mul ((ht.continuousAt.div h₁ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm))).add
      (ht.continuousAt.div h₂ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)))))

private theorem halfDiscLog_nonneg {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    0 ≤ halfDiscLog R z := by
  have hD : 0 < R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  apply Real.log_nonneg
  rw [one_le_div hD]
  nlinarith [norm_nonneg ((R : ℂ) ^ 2 - z ^ 2),density_sq R z,
    show 0 ≤ 4 * R ^ 2 * height z ^ 2 by positivity]

namespace BoundaryPiece
variable {D : Set ℂ} {v : ℂ → ℂ} {u : ℂ → ℝ} {R M : ℝ}

private theorem traces (b : BoundaryPiece D v u R M)
    (p : ℂ) (hp : p ∈ frontier D) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝[D] p, lowerBarrier R (M * R + 1 / 2) (v z) - u z < δ ∧
      u z - upperBarrier R (v z) < δ := by
  have hR := b.radius
  have hM := b.bound
  rcases b.boundary p hp with ⟨_,ht⟩ | ⟨hy,hr,hv,hu,hl⟩
  · filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ)),
      ht.eventually (gt_mem_nhds hδ)] with z hz h₁ h₂
    have hn : 0 ≤ (M * R + 1 / 2) * endKernels R (v z) := by
      unfold endKernels height; positivity
    have hg := halfDiscLog_nonneg (b.image z hz).2
    unfold lowerBarrier upperBarrier
    constructor <;> linarith
  · have hlow := (lower_continuous (R := R) (C := M * R + 1 / 2) hy).tendsto.comp hv
    have ha : lowerBarrier R (M * R + 1 / 2) (v p) - u p < δ :=
      lt_of_le_of_lt (sub_nonpos.mpr ((lower_arc hM hy hr).trans hl)) hδ
    have hd : Tendsto (fun z => R ^ 2 - ‖v z‖ ^ 2) (𝓝[D] p) (𝓝 0) := by
      rw [← show R ^ 2 - ‖v p‖ ^ 2 = 0 by rw [hr,sub_self]]
      exact (hv.tendsto.norm.pow 2).const_sub (R ^ 2)
    have hn := ((hv.tendsto.pow 2).const_sub ((R : ℂ) ^ 2)).norm
    have hpos : 0 < ‖(R : ℂ) ^ 2 - v p ^ 2‖ := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro he
      have hh := density_sq R (v p)
      rw [← he,hr] at hh
      nlinarith [show 0 < 4 * R ^ 2 * height (v p) ^ 2 by positivity]
    have hF := hu.tendsto.add ((logHeight_smooth hy).continuousAt.tendsto.comp hv)
    have hlm := hF.rexp.mul hd
    rw [mul_zero] at hlm
    filter_upwards [self_mem_nhdsWithin,(hlow.sub hu.tendsto).eventually (gt_mem_nhds ha),
      hlm.eventually_lt hn hpos] with z hz hz₁ hz₂
    refine ⟨hz₁, ?_⟩
    have hpos' : 0 < R ^ 2 - ‖v z‖ ^ 2 := by nlinarith [(b.image z hz).2,norm_nonneg (v z)]
    have he : u z + logHeight (v z) < halfDiscLog R (v z) := by
      have hg := (lt_div_iff₀ hpos').mpr hz₂
      exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hg)).mpr hg
    unfold upperBarrier
    unfold logHeight at he
    linarith

/-- The two barrier comparisons on a proper piece, including all critical points. -/
theorem compared (b : BoundaryPiece D v u R M) :
    ∀ z ∈ D, Compared R (M * R + 1 / 2) (v z) (u z) := by
  let C := M * R + 1 / 2
  have hc : 0 ≤ C := by
    have := b.bound
    have := b.radius
    unfold C
    positivity
  have h₁ (z) (hz : z ∈ D) := lower_equation hc (b.image z hz).1 R
  have h₂ (z) (hz : z ∈ D) := upper_equation (b.image z hz).1 (b.image z hz).2
  have hl (z) (hz : z ∈ D) : ContDiffAt ℝ ∞ (lowerBarrier R C ∘ v) z :=
    (h₁ z hz).1.comp z ((b.hol z hz).contDiffAt.restrict_scalars ℝ)
  have hh (z) (hz : z ∈ D) : ContDiffAt ℝ ∞ (upperBarrier R ∘ v) z :=
    (h₂ z hz).1.comp z ((b.hol z hz).contDiffAt.restrict_scalars ℝ)
  intro z hz
  constructor
  · refine cone_compare (P := deriv v) b.opened b.bounded hl b.smooth ?_
      (fun w hw => (b.equation w hw).le) ?_ z hz
    · intro w hw
      rw [Levi.CP2.ConeMetric.lap_comp ((h₁ w hw).1.of_le (by exact WithTop.coe_le_coe.mpr le_top)) (b.hol w hw)]
      exact le_trans (le_of_eq (by simp only [Function.comp_apply]; ring))
        (mul_le_mul_of_nonneg_left (h₁ w hw).2 (sq_nonneg _))
    · exact fun p hp δ hδ => (b.traces p hp δ hδ).mono fun _ hx => hx.1
  · refine cone_compare (P := deriv v) b.opened b.bounded b.smooth hh
      (fun w hw => (b.equation w hw).ge) ?_ ?_ z hz
    · intro w hw
      rw [Levi.CP2.ConeMetric.lap_comp ((h₂ w hw).1.of_le (by exact WithTop.coe_le_coe.mpr le_top)) (b.hol w hw),
        (h₂ w hw).2,Function.comp_apply]
      exact le_of_eq (by ring)
    · exact fun p hp δ hδ => (b.traces p hp δ hδ).mono fun _ hx => hx.2

/-- Equation (16) deduced from the local geometry and boundary data. -/
theorem uniform_estimate (b : BoundaryPiece D v u R M) {z : ℂ} (hz : z ∈ D)
    (hi : ‖v z‖ ≤ R / 2) :
    |u z + Real.log (2 * height (v z))| ≤
      boundaryConstant R (M * R + 1 / 2) * height (v z) := by
  have hR := b.radius
  have hM := b.bound
  exact equation_16 hR (by positivity) hi (b.compared z hz)

end BoundaryPiece

/-- Local data for an approaching tangency of a cut, in the normal form (14).
The value `q z` is shifted to zero by a real translation. `K` is the set
of exceptional parameters. The chart correction is continuous through `K`. -/
structure ContactData (K : Set ℂ) (z : ℂ) where
  q : ℂ → ℂ
  hol : AnalyticAt ℂ q z
  centered : q z = 0
  u : ℂ → ℂ → ℝ
  R : ℝ
  M : ℝ
  radius : 0 < R
  bound : 0 ≤ M
  domain : ℂ → Set ℂ
  pieces : ∀ᶠ w in 𝓝[Kᶜ] z,
    0 < height (q w) ∧
    (∀ ξ : ℂ, ‖ξ‖ < contactRadius (q w) → ξ ∈ domain w) ∧
    BoundaryPiece (domain w) (fun ξ => q w + ξ ^ 2) (u w) R M
  correction : ℂ → ℂ
  regular : ContinuousAt correction z

namespace ContactData
variable {K : Set ℂ} {z : ℂ}

/-- In the frame `dv`, (7) has `S = 0` and `Pξ = 2`. -/
def B (D : ContactData K z) (w : ℂ) :=
  deriv D.q w * contactDerivative (D.u w) ^ 2 + D.correction w

/-- The first derivative at the contact tends to zero from either side. -/
theorem derivative_tendsto (D : ContactData K z) :
    Tendsto (fun w => contactDerivative (D.u w)) (𝓝[Kᶜ] z) (𝓝 0) := by
  obtain ⟨_,_,est⟩ := planar_estimate flat_gradient
  have hq : Tendsto D.q (𝓝[Kᶜ] z) (𝓝 0) :=
    D.centered ▸ D.hol.continuousAt.continuousWithinAt.tendsto
  have he : Tendsto (fun w => height (D.q w)) (𝓝[Kᶜ] z) (𝓝 0) := by
    simpa [height,Function.comp_def] using (Complex.continuous_im.abs.tendsto 0).comp hq
  have hR := D.radius
  have hM := D.bound
  have ha : ∀ᶠ w in 𝓝[Kᶜ] z, ContactMetric D.R (D.M * D.R + 1 / 2) (D.q w) (D.u w) := by
    filter_upwards [D.pieces, hq.eventually (Metric.ball_mem_nhds 0
      (by positivity : 0 < D.R / 4))] with w hw hn
    obtain ⟨ht,hi,hp⟩ := hw
    rw [dist_zero_right] at hn
    refine ⟨ht,hn.le,fun ξ hξ => hp.smooth ξ (hi ξ hξ),
      fun ξ hξ => hp.compared ξ (hi ξ hξ), ?_⟩
    intro ξ hξ
    have hd : HasDerivAt (fun t : ℂ => D.q w + t ^ 2) (2 * ξ) ξ := by
      simpa using ((hasDerivAt_id' ξ).pow 2).const_add (D.q w)
    rw [hp.equation ξ (hi ξ hξ),hd.deriv]
  exact derivative_limit est hR (by positivity) ha he

/-- Only the frame correction survives in the limit. -/
theorem tendsto_B (D : ContactData K z) :
    Tendsto D.B (𝓝[Kᶜ] z) (𝓝 (D.correction z)) := by
  have hd := D.derivative_tendsto
  have hdq : Tendsto (deriv D.q) (𝓝[Kᶜ] z) (𝓝 (deriv D.q z)) :=
    D.hol.deriv.continuousAt.continuousWithinAt.tendsto
  have hc : Tendsto D.correction (𝓝[Kᶜ] z) (𝓝 (D.correction z)) :=
    D.regular.continuousWithinAt.tendsto
  simpa [B] using (hdq.mul (hd.pow 2)).add hc

theorem has_limit (D : ContactData K z) :
    ∃ b, Tendsto D.B (𝓝[Kᶜ] z) (𝓝 b) :=
  ⟨D.correction z,D.tendsto_B⟩

/-- The actual coefficients in (7) after a regular change of frame.
Here `g` is the frame multiplier and `t` its vertical logarithmic derivative.
The limit follows from (10) and continuity of `t` across the cut. -/
theorem frame_limit (D : ContactData K z) {g t : ℂ → ℂ}
    (hg : ∀ᶠ w in 𝓝[Kᶜ] z, g w ≠ 0) (ht : ContinuousAt t z) :
    Tendsto (fun w => coeff (g w * deriv D.q w) (g w * (0 - deriv D.q w * t w))
      (g w * 2) (contactDerivative (D.u w) - t w / 2))
      (𝓝[Kᶜ] z) (𝓝 (-(deriv D.q z * t z ^ 2) / 4)) := by
  have hdq : Tendsto (deriv D.q) (𝓝[Kᶜ] z) (𝓝 (deriv D.q z)) :=
    D.hol.deriv.continuousAt.continuousWithinAt.tendsto
  have h₀ : Tendsto t (𝓝[Kᶜ] z) (𝓝 (t z)) := ht.continuousWithinAt.tendsto
  have h₁ := (hdq.mul (D.derivative_tendsto.pow 2)).add
    ((hdq.mul (h₀.pow 2)).neg.div_const (4 : ℂ))
  simp only [show (0 : ℂ) ^ 2 = 0 by norm_num,mul_zero,zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [hg] with w hw
  rw [coeff_frame _ _ _ _ _ _ hw,coeff]
  ring

end ContactData
end Levi.ConePencil
