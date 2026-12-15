import Levi.BundleDC
import Levi.RotateJac

/-! # Pairing exterior derivatives in the complex orientation -/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

abbrev Two (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X →L[ℝ] ℂ

def wedge {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A D : Two X) (a b c d : X) : ℂ :=
  A a b * D c d - A a c * D b d + A a d * D b c +
  A c d * D a b - A b d * D a c + A b c * D a d

def top (A D : Two PlanePair) := wedge A D (1,0) (Complex.I,0) (0,1) (0,Complex.I)

def topPair (a b : One PlanePair) (z : PlanePair) : ℝ := -(top (dOne a z) (dOne b z)).re

def chartForm (a : One Vec) (i : Fin 3) := pull (rep i) a

def model (k : ℝ) (v : Vec) := -(k/2) * Real.log (weight v)
def canonical (k : ℝ) := dc (model k)

def Basic (a : One Vec) : Prop :=
  SmoothOff ∅ a ∧ Equivariant ∅ a ∧ ∀ v : Vec, v ≠ 0 → ∀ c : ℂ, a v (c • v) = 0

def Compatible (a : One Vec) : Prop :=
  ∀ (i : Fin 3) (z : PlanePair), z.1 ≠ 0 → ∀ u v : PlanePair,
    dOne (chartForm a i) z u v = dOne (chartForm a (i+1)) (rotateCoord z)
      (fderiv ℝ rotateCoord z u) (fderiv ℝ rotateCoord z v)

def Glued (a b : One Vec) (f : P → ℝ) : Prop :=
  ∀ i z, topPair (chartForm a i) (chartForm b i) z = chartDensity z * f ((chart i).symm z)

end Levi.CP2.Bundle
