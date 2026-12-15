import Levi.BundleReference
import Levi.BundleSolution

/-! # The combined primitive and its differential in homogeneous coordinates -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

open scoped ComplexConjugate

def alt (a : Vec → ℂ) (D : Vec → Vec → ℂ) (p q r : Vec) :=
  a p * D q r - a q * D p r + a r * D p q

def cs (a b : One Vec) (v p q r : Vec) : ℂ :=
  alt (fun w => a v w) (fun w t => dOne b v w t) p q r

def psiTerm {d : ℕ} (F : Form d) (L : Vec → ℝ) (v p q r : Vec) : ℂ :=
  (Real.exp (2 * L v) : ℂ) * alt (fun w => conj (beta F v w)) (torsion F L v) p q r

def xi {d : ℕ} (F : Form d) (L : Vec → ℝ) (a b : One Vec) (v p q r : Vec) : ℂ :=
  let A := dc L
  let S := A - a
  (-1) * (cs a A v p q r + cs a S v p q r) -
  (cs (S-b) S v p q r + cs (S-b) b v p q r) - psiTerm F L v p q r

def dThree (X : Vec → Vec → Vec → Vec → ℂ) (v p q r s : Vec) : ℂ :=
  fderiv ℝ (fun y => X y q r s) v p - fderiv ℝ (fun y => X y p r s) v q +
  fderiv ℝ (fun y => X y p q s) v r - fderiv ℝ (fun y => X y p q r) v s

def flux (f : Vec → ℝ) (X : Vec → Vec → Vec → Vec → ℂ) (v p q r s : Vec) : ℂ :=
  (fderiv ℝ f v p : ℂ) * X v q r s - (fderiv ℝ f v q : ℂ) * X v p r s +
  (fderiv ℝ f v r : ℂ) * X v p q s - (fderiv ℝ f v s : ℂ) * X v p q r

def sample (T : Vec → Vec → Vec → Vec → ℂ) (i j : Fin 3) : ℂ :=
  T (eps i) (Complex.I • eps i) (eps j) (Complex.I • eps j)

def contract (v : Vec) (T : Vec → Vec → Vec → Vec → ℂ) : ℝ :=
  weight v ^ 2 / 2 * ∑ i : Fin 3, ∑ j : Fin 3, (sample T i j).re

def totalXi (h : Presents F B) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ) (u : P → ℝ) :=
  xi F (potential (twist d) (correctedLog h K j χ u)) (liftedEta h K j χ u) (referenceB h j χ)

end Levi.CP2.Bundle
