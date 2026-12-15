import Levi.LineGerm
import Levi.ProjectiveTools
import Levi.Algebraicity

/-! # Local polynomials and tests on compact neighborhoods -/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

inductive Poly : (D₂ → ℂ) → Prop
  | const (a : ℂ) : Poly (fun _ => a)
  | fst : Poly Prod.fst
  | snd : Poly Prod.snd
  | add {f g : D₂ → ℂ} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g : D₂ → ℂ} : Poly f → Poly g → Poly (fun x => f x * g x)
theorem Poly.pow {f : D₂ → ℂ} (hf : Poly f) (n : ℕ) : Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (Poly.const 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
theorem Poly.sub {f g : D₂ → ℂ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Poly.const (-1)).mul hg)
theorem Poly.sum {I : Type} {f : I → D₂ → ℂ} (s : Finset I) (h : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Poly.const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

def Pushed (C : Set P) : Prop :=
  ∀ x ∈ C, ∃ w : ℂ → Vec, w 0 ≠ 0 ∧ point (w 0) = x ∧ AnalyticAt ℂ w 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), point (w z) ∈ interior C

def Nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Set P) (w : E → Vec) : Prop :=
  ∀ z : E, ‖z‖ ≤ 1 → DifferentiableAt ℂ w z ∧ 1/2 ≤ ‖w z‖ ∧ ‖w z‖ ≤ 2 ∧ point (w z) ∈ V

structure Atlas (C : Set P) (V : P → Set P) (I : Type) where
  w : I → D₂ → Vec
  small : ∀ i, ∃ x ∈ C, Nice (V x) (w i)
  inside : ∀ i z, ‖z‖ ≤ 1 → point (w i z) ∈ C
  disks : ∀ x ∈ C, ∃ (v : ℂ → Vec) (p : P), p ∈ C ∧ Nice (V p) v ∧ point (v 0) = x ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ i y, ‖y‖ ≤ 1/2 ∧ point (w i y) = point (v z)

def dil (i : Fin 3) (o : D₂) (t : ℂ) (v : Vec) : Vec :=
  t • v + ((1-t) * v i) • rep i o
def moved (i : Fin 3) (o : D₂) (t : ℂ) (x : P) : P :=
  point (dil i o t (ConeMetric.liftP x))
def dual (L : P → P) (i : Fin 3) (o : D₂) (t : ℂ) (x : P) := L (moved i o t x)
def Readable (F : ℂ → P → P) (d : ℝ) (V : Set P) : Prop :=
  ∃ j : Fin 3, ∀ t ∈ ball (1:ℂ) d, ∀ x ∈ V,
    F t x ∈ (chart j).source ∧ ‖rep j (chart j (F t x))‖ ≤ 2 ∧
    ∀ v : Vec, v ≠ 0 → point v = x → DifferentiableAt ℂ (rep j ∘ chart j ∘ F t ∘ point) v
end Levi.CP2.Ten
