import Levi.BundleTransition
import Levi.BundleWedge

/-!
# The transverse differential in a flow box

After subtracting the lift of the plaque differential, only a multiple
of the transverse differential remains. Its exterior derivative has a
common transverse factor, so its wedge square vanishes identically.
-/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ContDiff

def verticalCoeff (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z : PlanePair) : ℂ :=
  dc q z (0,1) - dc q z (1,0) * b z

theorem vertical_eq (q : PlanePair → ℝ) (b : PlanePair → ℂ) :
    dc q - eta q b = fun z => verticalCoeff q b z • ContinuousLinearMap.snd ℝ ℂ ℂ := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  have he : dc q z v = v.1 * dc q z (1,0) + v.2 * dc q z (0,1) := by
    rw [← dc_smul,← dc_smul,← map_add]
    simp
  have hc : complexPart (fderiv ℝ q z) = dc q z (1,0) := by
    simp [complexPart,dc_apply]
  change dc q z v - eta q b z v = verticalCoeff q b z * v.2
  rw [he,eta_eval,hc,verticalCoeff]
  ring

variable {q : PlanePair → ℝ} {b : PlanePair → ℂ} {z : PlanePair}

theorem verticalCoeff_diff (hq : ContDiffAt ℝ ∞ q z) (hb : ContDiffAt ℝ ∞ b z) :
    DifferentiableAt ℝ (verticalCoeff q b) z := by
  have hd (v : PlanePair) : ContDiffAt ℝ ∞ (fun y => dc q y v) z :=
    (dc_smooth hq).clm_apply contDiffAt_const
  exact ((hd (0,1)).sub ((hd (1,0)).mul hb)).differentiableAt (by simp)

theorem vertical_diff (hq : ContDiffAt ℝ ∞ q z) (hb : ContDiffAt ℝ ∞ b z) :
    DifferentiableAt ℝ (dc q - eta q b) z := by
  rw [vertical_eq]
  exact ((verticalCoeff_diff hq hb).hasFDerivAt.smul_const _).differentiableAt

theorem vertical_dOne (hq : ContDiffAt ℝ ∞ q z) (hb : ContDiffAt ℝ ∞ b z)
    (u v : PlanePair) :
    dOne (dc q - eta q b) z u v =
      fderiv ℝ (verticalCoeff q b) z u * v.2 - fderiv ℝ (verticalCoeff q b) z v * u.2 := by
  rw [vertical_eq,dOne,fderiv_smul_const (verticalCoeff_diff hq hb) (ContinuousLinearMap.snd ℝ ℂ ℂ)]
  rfl

theorem vertical_wedge (hq : ContDiffAt ℝ ∞ q z) (hb : ContDiffAt ℝ ∞ b z)
    (u v w t : PlanePair) :
    let A := dOne (dc q - eta q b) z
    wedge A A u v w t = 0 := by
  simp only [wedge,vertical_dOne hq hb]
  ring

end Levi.CP2.Bundle
