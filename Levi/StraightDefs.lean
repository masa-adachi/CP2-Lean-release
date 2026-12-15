import Levi.ManuscriptBundle
import Levi.BundleXiNorm

/-! # Local flow data for an affine polynomial field -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {d : ℕ}
open scoped unitInterval
abbrev Paths := C(I, PlanePair)

def flatPath (x : PlanePair) : Paths := ContinuousMap.const _ x
def pathField (f : PlanePair → PlanePair) (hf : Continuous f) (u : Paths) : Paths :=
  ⟨f ∘ u,hf.comp u.continuous⟩

def vector (F : Form d) (i : Fin 3) (x : PlanePair) : PlanePair :=
  (F.A (rep i x) (i+2),-F.A (rep i x) (i+1))

def regPoint (F : Form d) (p : P) := ∃ v : Vec, ∃ hv : v ≠ 0, mk v hv = p ∧ F.A v ≠ 0

def FlowAt (f : PlanePair → PlanePair) (x e : PlanePair) : Prop :=
  ∃ G : PlanePair → PlanePair, AnalyticAt ℂ G 0 ∧
    (∀ᶠ t : ℂ in 𝓝 0, G (0,t) = x + t • e) ∧
    ∀ᶠ z in 𝓝 (0 : PlanePair), fderiv ℂ G z (1,0) = f (G z)

def Bidisk := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1

structure StraightBox (F : Form d) where
  e : PartialHomeomorph P PlanePair
  target : e.target = Bidisk
  forward : ∀ v : Vec, v ≠ 0 → point v ∈ e.source → AnalyticAt ℂ (e ∘ point) v
  backward : ∀ z ∈ e.target, ∃ s : PlanePair → Vec, AnalyticAt ℂ s z ∧
    ∀ᶠ y in 𝓝 z, s y ≠ 0 ∧ point (s y) = e.symm y
  transverse : ∀ v : Vec, v ≠ 0 → point v ∈ e.source → F.A v ≠ 0 ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w : Vec, (fderiv ℂ (e ∘ point) v w).2 = c * ∑ j, F.A v j * w j

end Levi.CP2.Bundle
