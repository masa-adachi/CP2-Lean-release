import Levi.ProjectiveFoliation

/-!
# Reachability for a homogeneous 1-form without choosing charts

We permit a new nonzero lift at each join of a piecewise differentiable path.
Only the projection of each endpoint matters.
-/
noncomputable section
namespace Levi.CP2
open Set

variable {d : ℕ}

structure TangentPath (F : Form d) (u : ℝ → Vec) : Prop where
  reg : ∀ t ∈ Icc (0:ℝ) 1, u t ≠ 0 ∧ F.A (u t) ≠ 0
  tangent : ∀ t ∈ Icc (0:ℝ) 1, ∃ w : Vec, HasDerivAt u w t ∧ (∑ j, F.A (u t) j * w j) = 0

inductive Travel (F : Form d) (p : P) : P → Prop
  | start : Travel F p p
  | next {u : ℝ → Vec} (hu : TangentPath F u)
      (h : Travel F p (point (u 0))) : Travel F p (point (u 1))

def Form.pathLeaf (F : Form d) (p : P) : Set P := {q | Travel F p q}

theorem Travel.trans {F : Form d} {p q r : P}
    (h : Travel F p q) (k : Travel F q r) : Travel F p r := by
  induction k with
  | start => exact h
  | next hu _ ih => exact .next hu ih

end Levi.CP2
