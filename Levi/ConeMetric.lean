import Levi.ProjectiveTools
import Levi.TransverseTheorem
import Levi.GradientSymbol
import Levi.ShiftedDomain

/-!
# The projective metric via functions of degree zero on the cone

We sum over the standard coordinates in ℂ³. The radial complex direction
of a lifted function is constant. The weight in the inverse metric is
the squared Euclidean length of the chosen homogeneous representative.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.FlowBox Levi.Transverse
open scoped Manifold ContDiff

def axis (v : Vec) (j : Fin 3) (z : ℂ) : Vec := v + z • (Pi.single j 1 : Vec)

@[simp] theorem axis_zero (v : Vec) (j : Fin 3) : axis v j 0 = v := by simp [axis]

theorem axis_deriv (v : Vec) (j : Fin 3) (z : ℂ) :
    HasDerivAt (axis v j) (Pi.single j 1 : Vec) z := by
  simpa only [axis,one_smul] using (((hasDerivAt_id' z).smul_const (Pi.single j 1 : Vec)).const_add v)

theorem axis_analytic (v : Vec) (j : Fin 3) (z : ℂ) : AnalyticAt ℂ (axis v j) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

def line {Y : Type*} (f : P → Y) (v : Vec) (j : Fin 3) (z : ℂ) := f (point (axis v j z))

@[simp] theorem line_zero {Y : Type*} (f : P → Y) (v : Vec) (j : Fin 3) :
    line f v j 0 = f (point v) := by simp [line]

def lapAt (f : P → ℝ) (v : Vec) :=
  weight v * ∑ j : Fin 3, planarLap (line f v j) 0

def dirSq (f : ℂ → ℝ) := (fderiv ℝ f 0 1)^2 + (fderiv ℝ f 0 Complex.I)^2

def gradSqAt (f : P → ℝ) (v : Vec) :=
  weight v * ∑ j : Fin 3, dirSq (line f v j)

def lap (f : P → ℝ) (x : P) := lapAt f (liftP x)
def grad (f : P → ℝ) (x : P) := Real.sqrt (gradSqAt f (liftP x))

def transSq (t : P → ℂ) (v : Vec) :=
  weight v * ∑ j : Fin 3, ‖deriv (line t v j) 0‖^2

def massAt {d : ℕ} (F : Form d) (v : Vec) := weight (F.A v) / weight v ^ (d+1)
def mass {d : ℕ} (F : Form d) (x : P) := massAt F (liftP x)
def trans (t : P → ℂ) (x : P) := transSq t (liftP x)
def logFrame {d : ℕ} (F : Form d) (t : P → ℂ) (x : P) :=
  (Real.log (mass F x) - Real.log (trans t x)) / 2

end Levi.CP2.ConeMetric
