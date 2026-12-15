import Levi.BundleRegular

/-! # Curvature defect and the density on the punctured cone -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

open scoped ComplexConjugate
variable {d : ℕ}

/-- The corrected logarithm in the homogeneous trivialization. -/
def potential (k : ℝ) (r : P → ℝ) (v : Vec) := model k v + r (point v)

def beta (F : Form d) (v : Vec) : Cov Vec :=
  ∑ j : Fin 3, F.A v j • (ContinuousLinearMap.proj j : Vec →L[ℝ] ℂ)

def eps (i : Fin 3) := (Pi.single i 1 : Vec)

def defect (F : Form d) (L : Vec → ℝ) (v u w : Vec) : ℂ :=
  dOne (dc L) v u w + (Real.exp (2 * L v) : ℂ) / 2 *
    (beta F v u * conj (beta F v w) - beta F v w * conj (beta F v u))

def torsion (F : Form d) (L : Vec → ℝ) (v u w : Vec) : ℂ :=
  dOne (beta F) v u w + dc L v u * beta F v w - dc L v w * beta F v u

def traceDef (H : Vec → Vec → ℂ) : ℝ :=
  ∑ i : Fin 3, (H (eps i) (Complex.I • eps i)).im

/-- The complex orientation on each pair of coordinate axes. -/
def planeSquare (H : Vec → Vec → ℂ) (u w : Vec) : ℝ :=
  let J := fun y : Vec => Complex.I • y
  (-2) * (H u (J u) * H w (J w) - H u w * H (J u) (J w) + H u (J w) * H (J u) w).re

def densityAt (F : Form d) (L : Vec → ℝ) (v : Vec) : ℝ :=
  weight v ^ 2 / 2 * ∑ i : Fin 3, ∑ j : Fin 3,
    (planeSquare (defect F L v) (eps i) (eps j) -
      4 * Real.exp (2 * L v) * ‖torsion F L v (eps i) (eps j)‖ ^ 2)

def density (F : Form d) (r : P → ℝ) (x : P) :=
  densityAt F (potential (twist d) r) (liftP x)

theorem beta_eval (F : Form d) (v u : Vec) :
    beta F v u = ∑ j, F.A v j * u j := by
  simp [beta]
@[simp] theorem beta_eps (F : Form d) (v : Vec) (i : Fin 3) : beta F v (eps i) = F.A v i := by
  simp [beta_eval,eps,Pi.single_apply]
theorem beta_smul (F : Form d) (v : Vec) (c : ℂ) (u : Vec) :
    beta F v (c • u) = c * beta F v u := by
  simp only [beta_eval,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Levi.CP2.Bundle
