import Levi.Reference
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Normalization of the affine Fubini–Study mass

The reference chart is modelled on a product of four real lines with its
product Lebesgue measure. The measurable equivalence with Euclidean space
preserves volume and allows radial integration in the Euclidean norm. This
fixes the factor in the smooth reference Chern number of Section 6.
-/

noncomputable section
namespace Levi.Reference
open MeasureTheory Filter Set Metric Levi.LocalStokes
open scoped Topology

private def radialPrimitive (t : ℝ) := (1 - (1 + t^2)⁻¹)^2 / 4

private theorem radial_derivative (t : ℝ) :
    HasDerivAt radialPrimitive (t ^ 3 * ((1+t^2)^3)⁻¹) t := by
  have ht : 1 + t^2 ≠ 0 := by positivity
  have h := (((((hasDerivAt_id' t).pow 2).const_add 1).inv ht).const_sub 1).pow 2
  unfold radialPrimitive
  convert h.div_const 4 using 1
  norm_num
  field_simp
  ring

private theorem radial_limit : Tendsto radialPrimitive atTop (𝓝 (1/4)) := by
  have h : Tendsto (fun t : ℝ => 1 + t^2) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 1 + t^2 by nlinarith [sq_nonneg (t-1)]) tendsto_id
  simpa [radialPrimitive] using (((tendsto_const_nhds (x := (1:ℝ))).sub
    h.inv_tendsto_atTop).pow 2).div_const 4

theorem radial_mass : (∫ t in Ioi (0:ℝ), t ^ 3 * ((1+t^2)^3)⁻¹) = 1/4 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => radial_derivative t)
    (fun t ht => by have := mem_Ioi.mp ht; positivity) radial_limit]
  norm_num [radialPrimitive]

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

private theorem ball_mass : (volume : Measure E₄).real (ball 0 1) = Real.pi^2 / 2 := by
  have hd : Module.finrank ℝ E₄ = 2 * 2 := by simp [E₄]
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even hd]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2 / 2)]

theorem mass_eq : (∫ x, rho x) = Real.pi ^ 2 / 2 := by
  have hd : Module.finrank ℝ E₄ = 4 := by simp [E₄]
  let f (r : ℝ) := ((1+r^2)^3)⁻¹
  have he : (fun x : E₄ => rho (EuclideanSpace.measurableEquiv (Fin 4) x)) =
      fun x => f ‖x‖ := by
    funext x
    simp only [rho,denominator,f,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rfl
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp' rho,
    he, integral_fun_norm_addHaar volume f, hd, ball_mass]
  simp only [show (4:ℕ)-1 = 3 from rfl,nsmul_eq_mul,smul_eq_mul,f,radial_mass]
  norm_num
  ring

theorem fs_volume : fs.real univ = Real.pi ^ 2 / 2 := by
  rw [Measure.real,fs,Measure.map_apply affine_continuous.measurable MeasurableSet.univ,
    preimage_univ,affine_mass,mass_eq]

theorem curvature_mass (k : ℝ) :
    2 * (2*k)^2 * (∫ x, rho x) = 4 * Real.pi^2 * k^2 := by
  rw [mass_eq]
  ring

end Levi.Reference
