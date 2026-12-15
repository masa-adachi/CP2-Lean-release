import Levi.TenDefs

/-! # Sections of a product of projective planes -/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

def Over (v : Vec) (p : P) := v ≠ 0 ∧ point v = p

def LocalLift (F : P → P) (V : Set P) : Prop :=
  ∃ j : Fin 3, ∀ x ∈ V, F x ∈ (chart j).source ∧ ‖rep j (chart j (F x))‖ ≤ 2 ∧
    ∀ v : Vec, v ≠ 0 → point v = x → DifferentiableAt ℂ (rep j ∘ chart j ∘ F ∘ point) v

structure Section (m e : ℕ) where
  ev : Vec → (Fin m → Vec) → ℂ
  hol : Differentiable ℂ (fun p : Vec × (Fin m → Vec) => ev p.1 p.2)
  hom : ∀ (c : ℂ) (u : Fin m → ℂ) (v : Vec) (w : Fin m → Vec),
    ev (c • v) (fun i => u i • w i) = c^e * (∏ i, u i) * ev v w

def Vanish {m e : ℕ} {κ : Type} [Fintype κ] (C : Set P) (G : Fin m → P → P)
    (F : κ → Section m e) (a : κ → ℂ) : Prop :=
  ∀ x ∈ C, ∀ v : Vec, Over v x → ∀ w : Fin m → Vec, (∀ j, Over (w j) (G j x)) →
    ∑ k, a k * (F k).ev v w = 0
end Levi.CP2.Ten
