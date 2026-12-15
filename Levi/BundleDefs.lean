import Levi.ManuscriptFS

/-!
# Complex-valued one-forms in real coordinates

A form on the projective plane is represented on the punctured cone.
Local expressions will be pulled back from holomorphic flow boxes.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

abbrev Cov (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℂ
abbrev One (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X → Cov X
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pull (f : X → Y) (a : One Y) (x : X) : Cov X :=
  (a (f x)).comp (fderiv ℝ f x)

def dOne (a : One X) (x : X) : X →L[ℝ] X →L[ℝ] ℂ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

def Equivariant (K : Set P) (a : One Vec) : Prop :=
  ∀ v : Vec, v ≠ 0 → point v ∈ Kᶜ → ∀ c : ℂ, c ≠ 0 →
    ∀ w : Vec, a (c • v) (c • w) = a v w

def SmoothOff (K : Set P) (a : One Vec) : Prop :=
  ∀ v : Vec, v ≠ 0 → point v ∈ Kᶜ → ContDiffAt ℝ ∞ a v

open ConeMetric
def size (a : One Vec) (x : P) : ℝ :=
  Real.sqrt (weight (liftP x)) * ‖a (liftP x)‖
def dSize (a : One Vec) (x : P) : ℝ :=
  weight (liftP x) * ‖dOne a (liftP x)‖

variable {I : Type*}
def box (B : Boxes P I) (i : I) : Vec → PlanePair := B.e i ∘ point
def change (B : Boxes P I) (j i : I) : PlanePair → PlanePair := B.e j ∘ (B.e i).symm

def shear (B : Boxes P I) (j i : I) (z : PlanePair) : ℂ :=
  (fderiv ℂ (change B j i) z (0,1)).1 / (fderiv ℂ (change B j i) z (1,0)).1

def blend (B : Boxes P I) {n : ℕ} (j : Fin n → I) (χ : Fin n → P → ℝ)
    (i : I) (z : PlanePair) : ℂ :=
  ∑ l, (χ l ((B.e i).symm z) : ℂ) * shear B (j l) i z

def combine (B : Boxes P I) {n : ℕ} (j : Fin n → I) (χ : Fin n → P → ℝ)
    (q : I → PlanePair → ℝ) (v : Vec) : Cov Vec :=
  ∑ l, χ l (point v) • pull (box B (j l)) (eta (q (j l)) 0) v

end Levi.CP2.Bundle
