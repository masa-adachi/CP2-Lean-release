import Levi.NineWeight
import Levi.LineGerm

/-! # Fixed graph charts, recentering and holomorphic normal weights in §7 -/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
abbrev X := ℂ × ℝ
def coeff (f : X → ℂ) (q : X) (l c : ℂ) (n : ℕ) :=
  (graphJet f q n - if n = 0 then l else 0) * c ^ n
def shift (q : X) (z : ℂ) : X := (q.1 + z,q.2)
def jets (f : X → ℂ) (q : X) (h : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  coeff f (shift q z) (graphSlope f (shift q z)) (h z) n
def ratio (a b c d : ℂ → ℂ) (p : D₂) :=
  (c p.1 + d p.1 * p.2) / (a p.1 + b p.1 * p.2)
def arc (f : X → ℂ) (q : X) (c : ℂ) (t : ℝ) := (f (q.1,q.2+t) - f q) / c

variable {K : Set P} {x y : P} (A : GraphView K x) (B : GraphView K y)
def pt (q : X) : D₂ := (q.1,A.f q)
def loc (q : X) := A.e.symm (pt A q)
def tr : D₂ → D₂ := B.e ∘ A.e.symm
def dz (u : D₂) : D₂ := fderiv ℂ (tr A B) u (1,0)
def dw (u : D₂) : D₂ := fderiv ℂ (tr A B) u (0,1)
def scale (u : D₂) (v : ℂ) := (dw A B u).2 - v * (dw A B u).1
def recovers (q : X) (s : D₂ → ℝ) : Prop :=
  s (pt A q) = q.2 ∧ DifferentiableAt ℝ s (pt A q) ∧
  ∀ᶠ u in 𝓝 (pt A q), A.e.symm u ∈ K → A.f (u.1,s u) = u.2
def good (q : X) : Prop :=
  q ∈ graphBox A.a A.b ∧ pt A q ∈ A.e.target ∧ loc A q ∈ K ∧ ∃ s, recovers A q s
structure Strong : Prop where
  forward : ∀ x ∈ A.e.source, ∀ i, x ∈ (chart i).source →
    AnalyticAt ℂ (A.e ∘ (chart i).symm) (chart i x)
  inv : ∀ u ∈ A.e.target, ∀ i, A.e.symm u ∈ (chart i).source →
    AnalyticAt ℂ (chart i ∘ A.e.symm) u
end Levi.CP2.Nine
