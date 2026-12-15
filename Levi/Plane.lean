import Levi.Transverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Flat Laplacian on the transverse plane

Use the two real coordinate vectors 1 and i. No factor of four is
inserted when differentiating in these real directions.
-/
noncomputable section
namespace Levi.Transverse

def planarLap (h : ℂ → ℝ) (x : ℂ) :=
  fderiv ℝ (fun z => fderiv ℝ h z 1) x 1 +
    fderiv ℝ (fun z => fderiv ℝ h z Complex.I) x Complex.I

end Levi.Transverse
