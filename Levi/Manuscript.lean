import Levi.LimitEnergy
import Levi.Neighborhood
import Levi.DirectionAgreement

/-!
# Logical status of the two main theorems

All implications in this file carry their analytic inputs as parameters.
In particular, the universal assertion that the full construction works
is as hard as Theorem A. We prove that equivalence explicitly below.
-/
noncomputable section
namespace Levi.CP2.Manuscript
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped Manifold

variable {I : Type} {B : Boxes P I} {K : Set P} {u : P → ℝ} {S : Initial B K}
    {Δ N : Operator} {k : ℝ}
variable {R W : Type} [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]

/-- The two scalar identifications in (6.2), and the weight from (3.4).
The trace equation is derived by applying the scalar PDE. -/
structure MatchesMetric (S : Initial B K) (Δ : Operator) (u : P → ℝ)
    (T : MetricData K k R W) : Prop where
  trace : ∀ y, (T.data.jet y).P.trace = Δ u y.val + S.Q y.val
  length : ∀ y, (T.data.jet y).l^2 * (T.data.jet y).β.mass =
    S.E y.val * Real.exp (2 * u y.val)
  weight : ∀ y, (T.data.m y)^2 = 1 + S.E y.val

theorem residual {T : MetricData K k R W} (h : Corrected S Δ N u) (hm : MatchesMetric S Δ u T)
    (y : Complement.Domain K) : (T.data.jet y).residual = 0 := by
  rw [Forms.Jet.residual,hm.trace,hm.length]
  exact h.2.2.1 y.val y.property

/-- The numerical conclusion of Proposition 2.2 after the geometric and
analytic realizations, for an arbitrary real twisting parameter. -/
theorem normal_square {T : MetricData K k R W} (hK : IsCompact K)
    (h : Corrected S Δ N u) (hm : MatchesMetric S Δ u T) : k^2 ≤ 0 :=
  T.square_nonpos (residual h hm) hK

def Realized (S : Initial B K) (Δ : Operator) (u : P → ℝ) (k : ℝ) : Prop :=
  ∃ (R W : Type) (_ : Ring R) (_ : Algebra ℂ R) (_ : NormedRing W) (_ : NormedAlgebra ℂ W),
    ∃ T : MetricData K k R W, MatchesMetric S Δ u T

/-- The remaining obligations on the complement, for one fixed K.
The operator and the gradient norm are supplied with the geometry.
The last field must produce the local energy estimates, cutoff and
coordinate partitions, not just the two scalar identities. -/
structure AnalyticSteps (B : Boxes P I) (K : Set P) (k : ℝ) where
  initial : Initial B K
  Δ : Operator
  N : Operator
  poisson : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ
  exhaustion : Barriers initial Δ → ∃ u, Nonempty (Exhaustion initial Δ N u)
  realize : ∀ u, Corrected initial Δ N u → Realized initial Δ u k

theorem proposition_2_2_of_steps (hw : B.atlas.Witness K) (A : AnalyticSteps B K k) :
    k^2 ≤ 0 := by
  obtain ⟨u,⟨limit⟩⟩ := A.exhaustion (A.initial.barriers hw A.poisson)
  have hu := limit.corrected hw.compact.isClosed
  obtain ⟨R,W,rR,aR,rW,aW,T,hT⟩ := A.realize u hu
  exact normal_square hw.compact hu hT

/-- Unproved input for A. Only the residual class from the earlier
algebraic reductions is required. -/
def Construction : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → Presents F B →
    ∀ K, ObstructionClass F B K → Nonempty (AnalyticSteps B K ((d:ℝ)+2))

theorem minimal_of_construction (a : Construction) : MinimalSetConjecture := by
  apply minimal_iff_restricted.mpr
  intro d I F B hr h K hk
  obtain ⟨A⟩ := a F B hr h K hk
  have hn := proposition_2_2_of_steps hk.1.witness A
  exact (not_lt_of_ge hn) (by positivity)

/-- This equivalence guards against mistaking the construction for
a harmless additional assumption. -/
theorem construction_iff_minimal : Construction ↔ MinimalSetConjecture :=
  ⟨minimal_of_construction, fun h _ _ F B hr hp K hk =>
    False.elim (h F B hr hp K hk.1.exceptional)⟩

theorem theoremA_of_construction (a : Construction) {d : ℕ} (F : Form d) (B : Boxes P I)
    (hr : F.Reduced) (h : Presents F B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  minimal_iff_closures.mp (minimal_of_construction a) F B hr h p hp

/-- Unproved coordinate preparation for §7. -/
def Preparation : Prop :=
  ∀ K, SmoothLeviFlat K → ∃ M, Carries K M ∧ Nonempty (Prepared K M)

/-- Unproved global extension and reduction from §8. It is enough to
match on a set dense in some smaller neighborhood of K. -/
def Globalization : Prop :=
  ∀ K, SmoothLeviFlat K → IsConnected K →
    ∀ U, IsOpen U → K ⊆ U → ∀ L, (∀ x ∈ U, LineAt L x) → Carries K L →
      ∃ (d : ℕ) (I : Type) (F : Form d) (B : Boxes P I), F.Reduced ∧ Presents F B ∧
        ∃ V W : Set P, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ W ⊆ V ∧ V ⊆ closure W ∧ MatchesOn F L W

theorem extension_of_steps (prep : Preparation) (global : Globalization)
    (hK : SmoothLeviFlat K) : Extends K := by
  obtain ⟨M,hM,⟨A⟩⟩ := prep K hK
  obtain ⟨U,ho,hs,L,he,hl⟩ := A.extend hK.compact
  obtain ⟨d,J,F,C,hr,h,V,W,hV,hK',hv,_,hd,hm⟩ :=
    global K hK hK.connected U ho hs L hl (hM.congr he)
  have hv' : ∀ y ∈ V, LineAt L y := fun y hy => hl y (hv hy)
  exact h.extends_of_match hr hV hK' hv' hM he
    (hm.of_dense hd fun y hy => (hv' y hy).2.1)

theorem theoremB_of_steps (a : Construction) (prep : Preparation)
    (global : Globalization) : SmoothNonexistence :=
  smooth_of_extension (fun _ => extension_of_steps prep global) (minimal_of_construction a)

end Levi.CP2.Manuscript
