import Levi.ConeCharts
import Levi.ProjectivePlaque

/-!
# Local cofactor formulas in two complex coordinates

The columns are a holomorphic lift and its two partial derivatives.
The Cramer numerators are vector fields on the two-dimensional domain.
All differentiations are on a single open patch.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped ContDiff Manifold

abbrev Pair := ℂ × ℂ
def det3 (a b c : Vec) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def unitVec (j : Fin 3) : Vec := Pi.single j 1
def colX (H : Pair → Vec) (x : Pair) := fderiv ℂ H x (1,0)
def colY (H : Pair → Vec) (x : Pair) := fderiv ℂ H x (0,1)
def delta (H : Pair → Vec) (x : Pair) := det3 (H x) (colX H x) (colY H x)
def minor0 (H : Pair → Vec) (j : Fin 3) (x : Pair) :=
  det3 (unitVec j) (colX H x) (colY H x)
def cof (H : Pair → Vec) (j : Fin 3) (x : Pair) : Pair :=
  (det3 (H x) (unitVec j) (colY H x),det3 (H x) (colX H x) (unitVec j))

def holoDiv (p : Pair → Pair) (x : Pair) : ℂ :=
  (fderiv ℂ p x (1,0)).1 + (fderiv ℂ p x (0,1)).2

def scaleW (H : Pair → Vec) (x : Pair) : ℝ := (weight (H x))⁻¹ ^ 2
def volumeW (H : Pair → Vec) (x : Pair) : ℝ := ‖delta H x‖^2 / weight (H x)^3

def evPair (v : Pair) : Cot Pair →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
def rankOne (v : Pair) : Bilinear (Cot Pair) := (evPair v).smulRight (evPair v)
def rankC (v : Pair) : Bilinear (Cot Pair) := rankOne v + rankOne (Complex.I • v)
def symbol (H : Pair → Vec) (x : Pair) : Bilinear (Cot Pair) :=
  scaleW H x • ∑ j : Fin 3, rankC (cof H j x)

def Hess (q : Pair → ℝ) (x v : Pair) := fderiv ℝ (fderiv ℝ q) x v v
def HessC (q : Pair → ℝ) (x v : Pair) := Hess q x v + Hess q x (Complex.I • v)

def drift (s : Pair → ℝ) (p : Pair → Pair) (x : Pair) : ℂ :=
  (fderiv ℝ s x (p x) : ℂ) + Complex.I * (fderiv ℝ s x (Complex.I • p x) : ℂ) +
    2 * (s x : ℂ) * star (holoDiv p x)

def LiftOn (e : PartialHomeomorph P Pair) (U : Set Pair) (H : Pair → Vec) : Prop :=
  IsOpen U ∧ U ⊆ e.target ∧ ∀ x ∈ U, AnalyticAt ℂ H x ∧ H x ≠ 0 ∧ point (H x) = e.symm x

end Levi.CP2.ConeMetric
