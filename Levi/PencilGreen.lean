import Levi.PencilVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Green's identity for the punctured fibers of a pencil

Section 5 of *Hyperbolic cone metrics and the Baum–Bott sum on a pencil of lines*
integrates the flux `F = r * conj (∂̄r)` on a punctured fiber. We can replace
the shrinking boundary circles by compactly supported Cauchy kernels. Put
`Kₐ(w) = 1/(w-a) - conj (w-a)` for `|w-a| < 1` and zero elsewhere. The
classical derivative `∂̄Kₐ` is minus the characteristic function of the unit
disc almost everywhere. Adding `dⱼ * conj cⱼ * Kₐ` cancels the principal
part at each root. The zero extension across the outer boundaries and
this correction leave a flux to which Fubini and the one-dimensional
fundamental theorem of calculus apply.

The hypotheses on the corrected flux record the required regularity on
almost every line and the integrability of the two first partial derivatives.
They allow a bounded discontinuity at each pole and countably many crossings
of the boundary on a generic line. No integral identity or sign is assumed.
-/

noncomputable section
namespace Levi.ConePencil
open MeasureTheory Filter Topology Set Metric Complex
open scoped ComplexConjugate

/-- A slice on which the fundamental theorem applies. -/
def GoodSlice (f g : ℝ → ℂ) : Prop :=
  Continuous f ∧ ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, HasDerivAt f (g x) x

private theorem slice_zero {f g : ℝ → ℂ} (hg : Integrable g)
    (h : GoodSlice f g) (hs : ∃ R : ℝ, ∀ x : ℝ, R < |x| → f x = 0) :
    (∫ x, g x) = 0 := by
  obtain ⟨hc,s,hsc,hd⟩ := h
  obtain ⟨R,hR⟩ := hs
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop R] with x hx
  change 0 = ∫ t in -x..x, g t
  rw [integral_eq_of_hasDerivWithinAt_off_countable f g hsc hc.continuousOn
      (fun t ht => hd t ht.2) hg.intervalIntegrable,
    hR x (hx.trans_le (le_abs_self x)), hR (-x) (by rw [abs_neg]; exact hx.trans_le (le_abs_self x)),
    sub_zero]

/-- Regularity needed after subtracting all principal parts. -/
structure SliceRegular (F : ℂ → ℂ) : Prop where
  boundedSupport : ∃ R : ℝ, ∀ z, R < ‖z‖ → F z = 0
  dx : Integrable (fun z => fderiv ℝ F z 1)
  dy : Integrable (fun z => fderiv ℝ F z I)
  horizontal : ∀ᵐ y : ℝ, GoodSlice (fun x => F ⟨x,y⟩) (fun x => fderiv ℝ F ⟨x,y⟩ 1)
  vertical : ∀ᵐ x : ℝ, GoodSlice (fun y => F ⟨x,y⟩) (fun y => fderiv ℝ F ⟨x,y⟩ I)

namespace SliceRegular
variable {F : ℂ → ℂ}

theorem int_dx (h : SliceRegular F) : (∫ z, fderiv ℝ F z 1) = 0 := by
  obtain ⟨R,hR⟩ := h.boundedSupport
  have hi : Integrable (fun p : ℝ × ℝ => fderiv ℝ F ⟨p.1,p.2⟩ 1) (volume.prod volume) :=
    ((volume_preserving_equiv_real_prod.symm _).integrable_comp h.dx.aestronglyMeasurable).mpr h.dx
  rw [← (volume_preserving_equiv_real_prod.symm).integral_comp
    measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ p : ℝ × ℝ, fderiv ℝ F ⟨p.1,p.2⟩ 1 ∂volume.prod volume) = 0
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_left_ae, h.horizontal] with y hy hgy
  exact slice_zero hy hgy ⟨R, fun x hx => hR _ (hx.trans_le (abs_re_le_norm ⟨x,y⟩))⟩

theorem int_dy (h : SliceRegular F) : (∫ z, fderiv ℝ F z I) = 0 := by
  obtain ⟨R,hR⟩ := h.boundedSupport
  have hi : Integrable (fun p : ℝ × ℝ => fderiv ℝ F ⟨p.1,p.2⟩ I) (volume.prod volume) :=
    ((volume_preserving_equiv_real_prod.symm _).integrable_comp h.dy.aestronglyMeasurable).mpr h.dy
  rw [← (volume_preserving_equiv_real_prod.symm).integral_comp
    measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ p : ℝ × ℝ, fderiv ℝ F ⟨p.1,p.2⟩ I ∂volume.prod volume) = 0
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae, h.vertical] with x hx hgx
  exact slice_zero hx hgx ⟨R, fun y hy => hR _ (hy.trans_le (abs_im_le_norm ⟨x,y⟩))⟩

end SliceRegular

/-- The complex derivative in the conjugate fiber variable. -/
def fiberBar (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (fderiv ℝ F w 1 + I * fderiv ℝ F w I) / 2

theorem SliceRegular.integrable_bar {F : ℂ → ℂ} (h : SliceRegular F) :
    Integrable (fiberBar F) :=
  (h.dx.add (h.dy.const_mul I)).div_const 2

theorem SliceRegular.integral_bar {F : ℂ → ℂ} (h : SliceRegular F) :
    (∫ z, fiberBar F z) = 0 := by
  unfold fiberBar
  rw [integral_div, integral_add h.dx (h.dy.const_mul I), integral_const_mul,
    h.int_dx, h.int_dy, mul_zero, add_zero, zero_div]

/-- A compactly supported Cauchy kernel with unit residue at `a`. -/
def poleKernel (a w : ℂ) : ℂ :=
  if dist w a < 1 then (w-a)⁻¹ - conj (w-a) else 0

/-- Multiplying the kernel by a specified residue. -/
def principalPart (a b w : ℂ) : ℂ := b * poleKernel a w

private theorem kernel_inner {a w : ℂ} (ha : w ≠ a) (hw : w ∈ ball a 1) :
    DifferentiableAt ℝ (poleKernel a) w ∧ fiberBar (poleKernel a) w = -1 := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) w).sub_const a
  have hi := ((hasFDerivAt_inv (sub_ne_zero.mpr ha)).restrictScalars ℝ).comp w hs
  have hc := conjCLE.hasFDerivAt.comp w hs
  have he : poleKernel a =ᶠ[𝓝 w] fun z => (z-a)⁻¹ - conj (z-a) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact if_pos hz
  have hd := (hi.sub hc).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt, ?_⟩
  unfold fiberBar
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I, smul_eq_mul]
  ring_nf
  simp; ring_nf; rw [I_sq]; ring

private theorem kernel_ae (a : ℂ) :
    ∀ᵐ w : ℂ, DifferentiableAt ℝ (poleKernel a) w ∧
      fiberBar (poleKernel a) w = (ball a 1).indicator (fun _ => (-1:ℂ)) w := by
  have hn : ∀ᵐ w : ℂ, w ∉ sphere a 1 := by
    rw [ae_iff]
    simpa using Measure.addHaar_sphere (volume : Measure ℂ) a 1
  filter_upwards [(countable_singleton a).ae_not_mem volume, hn] with w hw hnw
  by_cases hi : w ∈ ball a 1
  · rw [indicator_of_mem hi]
    exact kernel_inner hw hi
  · rw [indicator_of_not_mem hi]
    have hl : 1 < dist w a := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm hnw)
    have he : poleKernel a =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hl)] with z hz
      exact if_neg (not_lt.mpr (le_of_lt hz))
    have hd := (hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) w).congr_of_eventuallyEq he
    exact ⟨hd.differentiableAt, by simp [fiberBar,hd.fderiv]⟩

/-- Derivatives here and below are classical, evaluated almost everywhere. -/
theorem principalPart_bar (a b : ℂ) :
    ∀ᵐ w : ℂ, DifferentiableAt ℝ (principalPart a b) w ∧
      fiberBar (principalPart a b) w = -(ball a 1).indicator (fun _ => b) w := by
  filter_upwards [kernel_ae a] with w hw
  have hd := hw.1.hasFDerivAt.const_mul b
  refine ⟨hd.differentiableAt, ?_⟩
  calc
    fiberBar (principalPart a b) w = b * fiberBar (poleKernel a) w := by
      unfold principalPart fiberBar
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [hw.2]
      by_cases hi : w ∈ ball a 1 <;> simp [hi]

private theorem disk_integrable (a b : ℂ) :
    Integrable ((ball a 1).indicator (fun _ => b)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const.mpr (Or.inr measure_ball_lt_top)

private theorem disk_integral (a b : ℂ) :
    (∫ w, (ball a 1).indicator (fun _ => b) w) = (Real.pi:ℂ) * b := by
  rw [integral_indicator measurableSet_ball, setIntegral_const, Complex.real_smul]
  simp [measureReal_def, NNReal.coe_real_pi]

variable {ι : Type*} [Fintype ι]

/-- The regularized flux. With residue `-b j` this uses a plus sign. -/
def correctedFlux (F : ℂ → ℂ) (a b : ι → ℂ) (w : ℂ) : ℂ :=
  F w + ∑ j, principalPart (a j) (b j) w

private theorem bar_correctedFlux (F : ℂ → ℂ) (a b : ι → ℂ)
    (hf : ∀ᵐ w, DifferentiableAt ℝ F w) :
    ∀ᵐ w, fiberBar (correctedFlux F a b) w =
      fiberBar F w - ∑ j, (ball (a j) 1).indicator (fun _ => b j) w := by
  filter_upwards [hf, ae_all_iff.mpr (fun j => principalPart_bar (a j) (b j))] with w hw hk
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hk j).1.hasFDerivAt)
  rw [show (∑ j, (ball (a j) 1).indicator (fun _ => b j) w) =
      ∑ j, -fiberBar (principalPart (a j) (b j)) w from
        Finset.sum_congr rfl fun j _ => by rw [(hk j).2,neg_neg],
    Finset.sum_neg_distrib, sub_neg_eq_add]
  unfold correctedFlux fiberBar
  rw [(hw.hasFDerivAt.add hs).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Green's identity, simultaneously for all poles and all components.
The integrability of the classical derivative follows as well. -/
theorem green (F : ℂ → ℂ) (a b : ι → ℂ) (hf : ∀ᵐ w, DifferentiableAt ℝ F w)
    (h : SliceRegular (correctedFlux F a b)) :
    Integrable (fiberBar F) ∧ (∫ w, fiberBar F w) = (Real.pi:ℂ) * ∑ j, b j := by
  let g := fun j => (ball (a j) 1).indicator (fun _ => b j)
  have hi : ∀ j ∈ Finset.univ, Integrable (g j) := fun j _ => disk_integrable _ _
  have he : fiberBar F =ᵐ[volume]
      fun w => fiberBar (correctedFlux F a b) w + ∑ j, g j w := by
    filter_upwards [bar_correctedFlux F a b hf] with w hw
    exact (sub_add_cancel (fiberBar F w) (∑ j, g j w)).symm.trans
      (congrArg (· + ∑ j, g j w) hw.symm)
  refine ⟨(h.integrable_bar.add (integrable_finset_sum _ hi)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h.integrable_bar (integrable_finset_sum _ hi),
    h.integral_bar,zero_add,integral_finset_sum _ hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => disk_integral _ _

/-- Flux and metric data on a regular fiber, extended by zero outside
its cut domains. The values at poles are irrelevant to every integral. -/
structure PuncturedGreen (d c : ι → ℂ) where
  center : ι → ℂ
  r : ℂ → ℂ
  rbar : ℂ → ℂ
  ρ : ℂ → ℝ
  pole : ∀ j, Tendsto (fun w => (w-center j) * r w) (𝓝[≠] (center j)) (𝓝 (-d j))
  value : ∀ j, Tendsto rbar (𝓝[≠] (center j)) (𝓝 (c j))
  pde : ∀ᵐ w, DifferentiableAt ℝ r w ∧ DifferentiableAt ℝ rbar w ∧
    dbar r w = rbar w ∧ dz rbar w = 2 * (ρ w : ℂ)^2 * r w
  regular : SliceRegular (correctedFlux (fun z => r z * conj (rbar z)) center
    (fun j => d j * conj (c j)))

namespace PuncturedGreen
variable {d c : ι → ℂ} (h : PuncturedGreen d c)

/-- The integrand of (9). -/
def density (w : ℂ) : ℝ := ‖h.rbar w‖^2 + 2 * h.ρ w ^ 2 * ‖h.r w‖^2

theorem density_nonneg (w : ℂ) : 0 ≤ h.density w := by
  unfold density
  positivity

theorem diff : ∀ᵐ w, DifferentiableAt ℝ (fun z => h.r z * conj (h.rbar z)) w := by
  filter_upwards [h.pde] with w hw
  exact hw.1.mul (conjCLE.hasFDerivAt.comp w hw.2.1.hasFDerivAt).differentiableAt

theorem eq : ∀ᵐ w, fiberBar (fun z => h.r z * conj (h.rbar z)) w =
    Complex.ofReal (h.density w) := by
  filter_upwards [h.pde] with w hw
  exact flux_eq hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

theorem integrable : Integrable h.density := by
  have hi := (green _ _ _ h.diff h.regular).1.congr h.eq
  exact hi.re

/-- The factor π and its sign include the clockwise orientation of the
inner boundaries in the punctured formulation. -/
theorem energy_identity :
    (↑(∫ w, h.density w) : ℂ) = (Real.pi:ℂ) * ∑ j, d j * conj (c j) := by
  rw [← integral_complex_ofReal, ← (green _ _ _ h.diff h.regular).2]
  exact integral_congr_ae (EventuallyEq.symm h.eq)

include h in
theorem identity :
    ∃ E : ℝ, 0 ≤ E ∧ (∑ j, d j * conj (c j)) = (E:ℂ) / (Real.pi:ℂ) := by
  refine ⟨∫ w, h.density w, integral_nonneg h.density_nonneg, ?_⟩
  rw [eq_div_iff (ofReal_ne_zero.mpr Real.pi_ne_zero), mul_comm]
  exact h.energy_identity.symm

include h in
theorem nonneg : 0 ≤ (∑ j, d j * conj (c j)).re := by
  obtain ⟨E,hE,he⟩ := h.identity
  rw [he, ← ofReal_div, ofReal_re]
  exact div_nonneg hE Real.pi_pos.le

end PuncturedGreen


section Estimates

/-- A first-order pole in two real dimensions is locally integrable.
Polar coordinates reduce the radial integral to the length of an interval. -/
theorem integrableOn_inv_dist (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z => ‖z-a‖⁻¹) (ball (0:ℂ) R) := by
  let S := |R| + ‖a‖ + 1
  have hS : 0 < S := by unfold S; positivity
  let k := (Iio S).indicator (fun t : ℝ => t⁻¹)
  have hrad : (∫ t in Ioi (0:ℝ), t • k t) = S := by
    calc
      (∫ t in Ioi (0:ℝ), t • k t) =
          ∫ t in Ioi (0:ℝ), (Iio S).indicator (fun _ => (1:ℝ)) t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        by_cases hs : t ∈ Iio S
        · simp [k,hs,(mem_Ioi.mp ht).ne']
        · simp [k,hs]
      _ = S := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
          setIntegral_const, Real.volume_real_Ioo_of_le hS.le]
        simp
  have hi : Integrable (fun z : ℂ => k ‖z‖) := by
    by_contra hn
    have hpos := integral_fun_norm_addHaar (volume : Measure ℂ) k
    rw [integral_undef hn, Complex.finrank_real_complex] at hpos
    norm_num [hrad, measureReal_def, NNReal.coe_real_pi] at hpos
    exact hpos.elim Real.pi_ne_zero (fun hz => hS.ne' (hrad.symm.trans hz))
  have ht : Integrable (fun z => k ‖z-a‖) := hi.comp_sub_right a
  refine ht.integrableOn.congr_fun ?_ measurableSet_ball
  intro z hz
  have hl : ‖z-a‖ < S := by
    have := mem_ball_zero_iff.mp hz
    unfold S
    linarith [norm_sub_le z a, le_abs_self R]
  exact indicator_of_mem (show ‖z-a‖ ∈ Iio S from hl) _

/-- Explicit conditions for the regularity of a corrected flux.
The estimate allows one inverse distance at each simple pole. Countable
crossings apply to the domain boundaries and the unit circles of the
correction kernels together. -/
structure SliceBounds (F : ℂ → ℂ) (a : ι → ℂ) : Prop where
  boundedSupport : ∃ R : ℝ, ∀ z, R < ‖z‖ → F z = 0
  continuous : ∀ z ∉ range a, ContinuousAt F z
  horizontal : ∀ᵐ y : ℝ, {x : ℝ | ¬ DifferentiableAt ℝ F ⟨x,y⟩}.Countable
  vertical : ∀ᵐ x : ℝ, {y : ℝ | ¬ DifferentiableAt ℝ F ⟨x,y⟩}.Countable
  estimate : ∃ C : ℝ, ∀ᵐ z, ‖fderiv ℝ F z‖ ≤ C * (1 + ∑ j, ‖z-a j‖⁻¹)

variable {F : ℂ → ℂ} {a : ι → ℂ}

theorem SliceBounds.integrable_dir (h : SliceBounds F a) (v : ℂ) :
    Integrable (fun z => fderiv ℝ F z v) := by
  obtain ⟨R,hR⟩ := h.boundedSupport
  obtain ⟨C,hC⟩ := h.estimate
  let B := ball (0:ℂ) (R+1)
  have hi : IntegrableOn (fun _ => (1:ℝ)) B := integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  have hj : IntegrableOn (fun z => ∑ j, ‖z-a j‖⁻¹) B :=
    integrable_finset_sum _ fun j _ => integrableOn_inv_dist (a j) _
  have hin : IntegrableOn (fun z => fderiv ℝ F z v) B := by
    apply (((hi.add hj).const_mul C).mul_const ‖v‖).mono'
    · exact (measurable_fderiv_apply_const ℝ F v).aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae hC] with z hz
      exact ((fderiv ℝ F z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have he : B.indicator (fun z => fderiv ℝ F z v) = (fun z => fderiv ℝ F z v) := by
    funext z
    by_cases hz : z ∈ B
    · exact indicator_of_mem hz _
    rw [indicator_of_not_mem hz]
    have hl : R < ‖z‖ := by
      have := le_of_not_gt (mt mem_ball_zero_iff.mpr hz)
      linarith
    have he : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id.norm hl] with w hw
      exact hR w hw
    rw [he.fderiv_eq]
    simp
  exact he ▸ hin.integrable_indicator measurableSet_ball

private theorem goodSlice_of_line {p : ℝ → ℂ} {v : ℂ} (hp : ∀ t, HasDerivAt p v t)
    (hc : ∀ t, ContinuousAt F (p t)) (hd : {t | ¬ DifferentiableAt ℝ F (p t)}.Countable) :
    GoodSlice (fun t => F (p t)) (fun t => fderiv ℝ F (p t) v) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (hc t).comp (hp t).continuousAt), _,hd,?_⟩
  intro t ht
  have hf : DifferentiableAt ℝ F (p t) := not_not.mp ht
  exact hf.hasFDerivAt.comp_hasDerivAt t (hp t)

theorem SliceRegular.of_bounds (h : SliceBounds F a) : SliceRegular F where
  boundedSupport := h.boundedSupport
  dx := h.integrable_dir 1
  dy := h.integrable_dir I
  horizontal := by
    filter_upwards [h.horizontal, (countable_range (fun j => (a j).im)).ae_not_mem volume]
      with y hy hya
    refine goodSlice_of_line (p := fun x => ⟨x,y⟩) ?_ ?_ hy
    · intro t
      simp_rw [mk_eq_add_mul_I]
      simpa only [ofRealCLM_apply, ofReal_one] using
        (ofRealCLM.hasDerivAt (x := t)).add_const (y * I)
    · intro t
      apply h.continuous
      rintro ⟨j,hj⟩
      exact hya ⟨j,congrArg im hj⟩
  vertical := by
    filter_upwards [h.vertical, (countable_range (fun j => (a j).re)).ae_not_mem volume]
      with x hx hxa
    refine goodSlice_of_line (p := fun y => ⟨x,y⟩) ?_ ?_ hx
    · intro t
      simp_rw [mk_eq_add_mul_I]
      simpa only [ofRealCLM_apply, ofReal_one, one_mul] using
        ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
    · intro t
      apply h.continuous
      rintro ⟨j,hj⟩
      exact hxa ⟨j,congrArg re hj⟩

end Estimates

/-- A shrinking counterclockwise circle detects a simple pole even when
the integrand has nonzero antiholomorphic derivative. -/
theorem circle_limit {F : ℂ → ℂ} {a b : ℂ}
    (hp : Tendsto (fun w => (w-a) * F w) (𝓝[≠] a) (𝓝 b))
    (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, CircleIntegrable F a t) :
    Tendsto (fun t => ∮ w in C(a, t), F w) (𝓝[>] 0) (𝓝 (2 * Real.pi * I * b)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let η := ε / 2 / (2 * Real.pi)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,h⟩ : ∃ δ > (0:ℝ), ∀ w ∈ ball a δ ∩ {a}ᶜ, dist ((w-a) * F w) b < η :=
    ((nhdsWithin_hasBasis nhds_basis_ball _).tendsto_iff nhds_basis_ball).mp hp _ hη
  filter_upwards [hi, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with t hit ht hlt
  have ht' : 0 < t := ht
  have hc : (∫ _ : ℝ in (0:ℝ)..2 * Real.pi, I * b) = 2 * Real.pi * I * b := by
    rw [intervalIntegral.integral_const, Complex.real_smul, sub_zero, ofReal_mul, ofReal_ofNat]
    ring
  rw [dist_eq_norm, circleIntegral, ← hc, ← intervalIntegral.integral_sub hit.out
    intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans_lt ?_
  · intro θ _
    have hm := circleMap_mem_sphere a ht'.le θ
    have hh := h (circleMap a t θ)
      ⟨show dist (circleMap a t θ) a < δ from (mem_sphere.mp hm).trans_lt hlt,
        circleMap_ne_center ht'.ne'⟩
    rw [deriv_circleMap, smul_eq_mul, ← circleMap_sub_center a t θ, mul_comm _ I,
      mul_assoc, ← mul_sub, norm_mul, norm_I, one_mul]
    exact le_of_lt (by rwa [← dist_eq_norm])
  · rw [sub_zero,abs_of_pos Real.two_pi_pos, show η * (2 * Real.pi) = ε/2 from
      div_mul_cancel₀ _ Real.two_pi_pos.ne']
    exact half_lt_self hε

/-- In the orientation of the punctured domain the root contributes
`+π dⱼ conj cⱼ` after division by `2i`. -/
theorem PuncturedGreen.inner_limit {d c : ι → ℂ} (h : PuncturedGreen d c) (j : ι)
    (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, CircleIntegrable
      (fun w => h.r w * conj (h.rbar w)) (h.center j) t) :
    Tendsto (fun t => -(∮ w in C(h.center j, t), h.r w * conj (h.rbar w)) / (2 * I))
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * (d j * conj (c j)))) := by
  have hp : Tendsto (fun w => (w-h.center j) * (h.r w * conj (h.rbar w)))
      (𝓝[≠] (h.center j)) (𝓝 (-d j * conj (c j))) := by
    simp_rw [← mul_assoc]
    exact (h.pole j).mul (continuous_star.continuousAt.tendsto.comp (h.value j))
  have ht := (circle_limit hp hi).neg.div_const (2 * I)
  rwa [show -(2 * (Real.pi:ℂ) * I * (-d j * conj (c j))) / (2 * I) =
    Real.pi * (d j * conj (c j)) by field_simp; ring] at ht

end Levi.ConePencil
