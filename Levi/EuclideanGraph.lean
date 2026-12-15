import Levi.ConePoly
import Levi.InteriorBounds

/-!
# Local uniform graph closure of the flat Laplacian on ℂ³

The norm used for balls is the product norm. The trace is over the
six Euclidean coordinate directions, grouped in complex pairs.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff

def flatLap (f : Vec → ℝ) (x : Vec) : ℝ :=
  ∑ j : Fin 3, planarLap (f ∘ axis x j) 0

def along (u : Vec) (f : Vec → ℝ) (x : Vec) := fderiv ℝ f x u

def GradientBound : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec) (f : Vec → ℝ) (M : ℝ),
    0 ≤ M → (∀ z ∈ ball x r, ContDiffAt ℝ ∞ f z ∧ |f z| ≤ M ∧ |flatLap f z| ≤ M) →
    ‖fderiv ℝ f x‖ ≤ C * M

def GraphOn (U : Set Vec) (f g : Vec → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ u : ℕ → Vec → ℝ,
    (∀ n, ∀ y ∈ V, ContDiffAt ℝ ∞ (u n) y) ∧
    TendstoUniformlyOn u f atTop V ∧ TendstoUniformlyOn (fun n => flatLap (u n)) g atTop V

end Levi.CP2.ConeMetric
