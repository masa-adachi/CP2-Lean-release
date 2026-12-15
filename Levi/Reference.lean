import Levi.Projective
import Levi.LocalStokes
import Levi.Applications
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A positive reference integral on the projective plane

On the affine chart [1:z:w] we use the volume density of the Hermitian
matrix of the Fubini–Study metric. This fixes a normalization without
evaluating the total mass. A finite partition of the transgression into
coordinate divergences is the geometric input relating it to a new
reference form. If the latter vanishes on the deleted set, it keeps the
full positive mass on the complement, even for a deleted set of positive
measure.
-/

noncomputable section
open MeasureTheory Filter Function Set
open scoped NNReal
open Levi.LocalStokes Levi.Applications Levi.Forms

namespace Levi.Reference

def denominator (x : E) : ℝ := 1 + ∑ i, x i ^ 2

theorem denominator_pos (x : E) : 0 < denominator x :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def rho (x : E) : ℝ := (denominator x ^ 3)⁻¹

/-- Coefficients for the convention (i/2) dz_j ∧ d z̄_k. -/
def matrix (x : E) : Herm :=
  let d := denominator x ^ 2
  ⟨(1 + x 2 ^ 2 + x 3 ^ 2) / d, (1 + x 0 ^ 2 + x 1 ^ 2) / d,
    -(x 0 * x 2 + x 1 * x 3) / d, (x 1 * x 2 - x 0 * x 3) / d⟩

theorem matrix_square (x : E) : (matrix x).wedge (matrix x) = 2 * rho x := by
  have hd := (denominator_pos x).ne'
  simp only [matrix, Herm.wedge, rho]
  field_simp
  rw [denominator, Fin.sum_univ_four]
  ring

theorem rho_pos (x : E) : 0 < rho x := inv_pos.mpr (pow_pos (denominator_pos x) _)

theorem rho_continuous : Continuous rho := by
  have hd : Continuous denominator := continuous_const.add
    (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2)
  exact (hd.pow 3).inv₀ fun x => (pow_pos (denominator_pos x) 3).ne'

/-- Compare with the integrable Japanese bracket of order six in dimension four.
The norm on the Pi space is the maximum norm. -/
theorem rho_integrable : Integrable rho volume := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume)
    (r := 6) (by norm_num [E, Module.finrank_pi])
  refine hi.mono' rho_continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hsum : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_of_pos (rho_pos x), show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [rho, denominator, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hsum 1) 3)

theorem mass_positive : 0 < ∫ x, rho x :=
  integral_pos_of_integrable_nonneg_nonzero rho_continuous rho_integrable
    (fun x => (rho_pos x).le) (rho_pos 0).ne'

def affineMeasure : Measure E := volume.withDensity fun x => ENNReal.ofReal (rho x)

instance : IsFiniteMeasure affineMeasure := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal (f := rho)
    (Eventually.of_forall fun x => (rho_pos x).le)).mp rho_integrable.hasFiniteIntegral).ne

theorem affine_mass : (affineMeasure Set.univ).toReal = ∫ x, rho x := by
  rw [affineMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (rho_pos x).le) rho_integrable.aestronglyMeasurable).symm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X} {r : X → ℝ}

/-- Change of measure on the affine chart, the scale of the reference
curvature square, and a coordinate decomposition of the correction. -/
structure Data (μ : Measure X) (K : Set X) (r : X → ℝ) where
  affine : E → X
  weight : X → ℝ≥0
  measurable : Measurable weight
  change : MeasurePreserving affine affineMeasure (μ.withDensity fun x => weight x)
  scale : ℝ
  scale_pos : 0 < scale
  zero : ∀ x ∈ K, r x = 0
  correction : Decomposition μ (fun x => r x - scale * weight x)

namespace Data

variable (D : Data μ K r)

theorem weight_integrable : Integrable (fun x => (D.weight x : ℝ)) μ := by
  have hi : Integrable (fun _ : X => (1 : ℝ)) (μ.withDensity fun x => D.weight x) :=
    (D.change.integrable_comp aestronglyMeasurable_const).mp (integrable_const _)
  simpa only [NNReal.smul_def, smul_eq_mul, mul_one] using
    (integrable_withDensity_iff_integrable_smul D.measurable).mp hi

theorem weight_mass : (∫ x, (D.weight x : ℝ) ∂μ) = ∫ x, rho x := by
  have he := integral_withDensity_eq_integral_smul (μ := μ) D.measurable
    (fun _ => (1 : ℝ))
  rw [← D.change.map_eq, integral_map D.change.measurable.aemeasurable
    aestronglyMeasurable_const] at he
  simpa only [NNReal.smul_def, smul_eq_mul, mul_one, integral_const,
    Measure.real, affine_mass] using he.symm

include D in
theorem integrable : Integrable r μ := by
  have hi := D.correction.exactIntegral.integrable.add
    (D.weight_integrable.const_mul D.scale)
  simpa only [Pi.add_def, sub_add_cancel] using hi

include D in
theorem integrable_outside (hK : MeasurableSet K) :
    Integrable (fun y : ↥(Kᶜ : Set X) => r (y : X)) (outside μ K) :=
  (integrableOn_iff_comap_subtypeVal hK.compl).mp D.integrable.integrableOn

theorem integral (hK : MeasurableSet K) :
    (∫ y, r (y : X) ∂(outside μ K)) = D.scale * ∫ x, rho x := by
  have he := D.correction.exactIntegral.zero
  rw [integral_sub D.integrable (D.weight_integrable.const_mul D.scale),
    integral_const_mul, D.weight_mass, sub_eq_zero] at he
  rw [outside, integral_subtype_comap hK.compl r,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Kᶜ) (fun x hx => D.zero x (not_not.mp hx))]
  exact he

include D in
theorem positive (hK : MeasurableSet K) : 0 < ∫ y, r (y : X) ∂(outside μ K) := by
  rw [D.integral hK]
  exact mul_pos D.scale_pos mass_positive

end Data


section ProjectivePlane
open Levi.CP2

instance : BorelSpace P :=
  Subtype.borelSpace {p : Mat | ∃ v : Vec, v ≠ 0 ∧ proj v = p}

def lift (x : E) : Vec := ![1, ⟨x 0, x 1⟩, ⟨x 2, x 3⟩]

theorem lift_ne (x : E) : lift x ≠ 0 := nonzero_of_coord (i := 0) one_ne_zero

def affine (x : E) : P := mk (lift x) (lift_ne x)

theorem lift_continuous : Continuous lift := by
  have h (i j : Fin 4) : Continuous (fun x : E => (⟨x i, x j⟩ : ℂ)) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).add
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact h 0 1
  · exact h 2 3

theorem affine_continuous : Continuous affine := by
  have h : Continuous (fun x => proj (lift x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_proj (lift_ne x)).comp lift_continuous.continuousAt
  exact h.subtype_mk (fun x => (affine x).property)

theorem affine_injective : Injective affine := by
  intro x y he
  obtain ⟨c,_,hc⟩ := (mk_eq_iff (lift_ne x) (lift_ne y)).mp he
  have hone : c = 1 := by
    have h := congrFun hc 0
    simpa [lift] using h.symm
  rw [hone, one_smul] at hc
  have h₁ := congrFun hc 1
  have h₂ := congrFun hc 2
  ext i
  fin_cases i
  · exact congrArg Complex.re h₁.symm
  · exact congrArg Complex.im h₁.symm
  · exact congrArg Complex.re h₂.symm
  · exact congrArg Complex.im h₂.symm

/-- Fubini–Study volume in the normalization of `matrix`. The omitted
projective line has measure zero by construction. -/
def fs : Measure P := Measure.map affine affineMeasure

instance : IsFiniteMeasure fs := Measure.isFiniteMeasure_map _ _

theorem affine_measure : MeasurePreserving affine affineMeasure fs :=
  ⟨affine_continuous.measurable, rfl⟩

def canonical {K : Set P} {r : P → ℝ} {c : ℝ} (hc : 0 < c)
    (hz : ∀ x ∈ K, r x = 0) (C : Decomposition fs (fun x => r x - c)) :
    Data fs K r where
  affine := affine
  weight := fun _ => 1
  measurable := measurable_const
  change := by simpa using affine_measure
  scale := c
  scale_pos := hc
  zero := hz
  correction := by simpa using C

end ProjectivePlane
end Levi.Reference
