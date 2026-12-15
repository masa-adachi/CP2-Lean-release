import Levi.ProjectiveLimit

/-!
# From fixed-domain classical solutions to a corrected metric

No convergence or regularity of a limit is an input. The norms of all
fixed-order derivatives on compact subsets of the complement may have
order-dependent bounds. Green's identity is required on each individual
domain, with no estimate on its size uniform in the domain.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Set MeasureTheory Levi.FlowBox Levi.Complement Levi.Transverse
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K} {Δ N : Operator}

/-- Solutions extended by zero. The derivatives are needed only inside
the domains, while the zero extensions of the solutions are continuous. -/
structure DirichletFamily (S : Initial B K) (Δ N : Operator) where
  U : ℕ → Set (Domain K)
  compact : ∀ n, IsCompact (closure (U n))
  exhausts : ∀ y, ∀ᶠ n in atTop, y ∈ U n
  v : ℕ → P → ℝ
  g : ℕ → Domain K → ℝ
  continuous : ∀ n, Continuous (fun y : Domain K => v n y.val)
  zero : ∀ n, ∀ y ∉ U n, v n y.val = 0 ∧ g n y = 0
  grad : ∀ n, ∀ y ∈ U n, g n y = N (v n) y.val
  equation : ∀ n, ∀ y ∈ U n, Δ (v n) y.val + S.Q y.val - S.E y.val * Real.exp (2*v n y.val) = 0
  C : ℝ
  pos : 0 ≤ C
  bound : ∀ n, ∀ y ∈ U n, |v n y.val| ≤ C
  gradFinite : ∀ n, Integrable (fun y => (g n y)^2) (vol K)
  green : ∀ n, (∫ y, (g n y)^2 ∂vol K) =
    -(∫ y : Domain K, Δ (v n) y.val * v n y.val ∂vol K)
  interior : ChartBounds K v

namespace DirichletFamily
variable (H : DirichletFamily S Δ N)

theorem bounded (n : ℕ) (y : Domain K) : |H.v n y.val| ≤ H.C := by
  by_cases hy : y ∈ H.U n
  · exact H.bound n y hy
  · rw [(H.zero n _ hy).1,abs_zero]
    exact H.pos

theorem finite (n : ℕ) :
    Integrable (fun y => energy (H.g n y) (Real.sqrt (1+S.E y.val)) (H.v n y.val)) (vol K) := by
  let f := fun y : Domain K => (Real.sqrt (1+S.E y.val) * H.v n y.val)^2
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (H.compact n) ?_
    intro y hy
    apply subset_closure
    by_contra hn
    exact hy (by simp [f,(H.zero n y hn).1])
  have he : Continuous (fun y : Domain K => S.E y.val) :=
    S.continuous.comp_continuous continuous_subtype_val (fun y => y.property)
  have hf : Continuous f := (((continuous_const.add he).sqrt).mul (H.continuous n)).pow 2
  exact (H.gradFinite n).add (hf.integrable_of_hasCompactSupport hc)

theorem lap_integrable (n : ℕ) :
    Integrable (fun y : Domain K => Δ (H.v n) y.val * H.v n y.val) (vol K) := by
  let f := fun y : Domain K => (S.E y.val * Real.exp (2*H.v n y.val) - S.Q y.val) * H.v n y.val
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (H.compact n) ?_
    intro y hy
    apply subset_closure
    by_contra hn
    exact hy (by simp [f,(H.zero n y hn).1])
  have he : Continuous (fun y : Domain K => S.E y.val) :=
    S.continuous.comp_continuous continuous_subtype_val (fun y => y.property)
  have hq : Continuous (fun y : Domain K => S.Q y.val) :=
    continuous_iff_continuousAt.mpr fun y =>
      (S.smooth _ y.property).continuousAt.comp continuous_subtype_val.continuousAt
  have hf : Continuous f :=
    ((he.mul (continuous_const.mul (H.continuous n)).rexp).sub hq).mul (H.continuous n)
  apply (hf.integrable_of_hasCompactSupport hc).congr
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ H.U n
  · exact congrArg (fun z => z * H.v n y.val)
      (show S.E y.val * Real.exp (2 * H.v n y.val) - S.Q y.val = Δ (H.v n) y.val by
        linarith only [H.equation n y hy])
  · simp [f,(H.zero n y hy).1]

theorem test_eq (n : ℕ) :
    (fun y : Domain K => scalarTest (H.g n y) (S.E y.val) (H.v n y.val)
      (S.Q y.val - S.E y.val)) =
    (fun y : Domain K => (H.g n y)^2 + Δ (H.v n) y.val * H.v n y.val) := by
  funext y
  by_cases hy : y ∈ H.U n
  · have he : Δ (H.v n) y.val = S.E y.val * Real.exp (2 * H.v n y.val) - S.Q y.val := by
      linarith only [H.equation n y hy]
    rw [he]
    unfold scalarTest reaction
    ring
  · simp [scalarTest,(H.zero n y hy).1]

include H
theorem exhaustion (hc : IsClosed K) (hd : JetAction Δ) (hn : JetAction N) :
    ∃ u, Nonempty (Exhaustion S Δ N u) := by
  obtain ⟨φ,hφ,u,hu⟩ := H.interior.extract hc
  refine ⟨u,⟨⟨fun _ hx => hu.smooth_at hc hx,fun n => H.v (φ n),fun n => H.g (φ n),
    H.C,H.pos,fun n => H.bounded (φ n),hu.pointwise,?_,fun _ hx => hu.action hd hc hx,
    ?_,fun n => H.finite (φ n),?_,?_⟩⟩⟩
  · intro y
    apply (hu.action hn hc y.property).congr'
    exact (hφ.tendsto_atTop.eventually (H.exhausts y)).mono (fun _ hy => (H.grad _ y hy).symm)
  · intro x hx
    exact (hφ.tendsto_atTop.eventually (H.exhausts ⟨x,hx⟩)).mono
      (fun _ hy => H.equation _ ⟨x,hx⟩ hy)
  · intro n
    rw [H.test_eq (φ n)]
    exact (H.gradFinite _).add (H.lap_integrable _)
  · intro n
    rw [H.test_eq (φ n),integral_add (H.gradFinite _) (H.lap_integrable _),H.green,neg_add_cancel]

theorem corrected (hc : IsClosed K) (hd : JetAction Δ) (hn : JetAction N) :
    ∃ u, Corrected S Δ N u := by
  obtain ⟨u,⟨ex⟩⟩ := H.exhaustion hc hd hn
  exact ⟨u,ex.corrected hc⟩

end DirichletFamily
end Levi.CP2
