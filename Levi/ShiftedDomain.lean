import Levi.LinearExhaustion
import Levi.ShiftComparison

/-!
# Ordering the shifted Dirichlet solver on interior domains

The shift and the bound for the right-hand sides are chosen separately
on each compact closure. Only the barrier bound is uniform. No order
property of the linear solver is needed.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Set MeasureTheory Levi.FlowBox Levi.Complement Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold
variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K} {Δ : Operator}
variable {U : Set P}

def domainRhs (S : Initial B K) (U : Set P) :=
  rhs (U.indicator S.Q) (U.indicator S.E)

def ShiftedTheory (S : Initial B K) (Δ : Operator) (U : Set P) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ (solve : Operator) (ι : Type) (test negLap : ι → P → ℝ),
    (∀ i, Integrable (test i) (fs.restrict U)) ∧
    (∀ i, Integrable (negLap i) (fs.restrict U)) ∧
    (∀ v, DirRegular U v → let f := domainRhs S U k v
                           DirRegular U (solve f) ∧ (∀ x ∉ U, solve f x = 0) ∧
                           (∀ x ∈ U, -Δ (solve f) x + k * solve f x = f x) ∧
                           ∀ i, (∫ x in U, solve f x * (negLap i x + k * test i x) -
                             f x * test i x ∂fs) = 0) ∧
    ∀ w : P → ℝ, AEStronglyMeasurable w (fs.restrict U) →
      (∃ C : ℝ, ∀ᵐ x ∂fs.restrict U, |w x| ≤ C) →
      (∀ i : ι, (∫ x in U, w x * negLap i x -
        (S.Q x - S.E x * Real.exp (2*w x)) * test i x ∂fs) = 0) →
      ∃ v, v =ᵐ[fs.restrict U] w ∧ DirichletClass S Δ U v

theorem domainRhs_eq (S : Initial B K) {x : P} (hx : x ∈ U) (k : ℝ) (v : P → ℝ) :
    domainRhs S U k v x = rhs S.Q S.E k v x := by
  rw [domainRhs,rhs,rhs,indicator_of_mem hx,indicator_of_mem hx]

theorem domainRhs_out (S : Initial B K) {x : P} (hx : x ∉ U) (k : ℝ) (v : P → ℝ) :
    domainRhs S U k v x = k * v x := by
  rw [domainRhs,rhs,indicator_of_not_mem hx,indicator_of_not_mem hx,zero_add,zero_mul,sub_zero]

theorem Barriers.domainSolver (hb : Barriers S Δ) (hm : AtMax Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set P, IsOpen U → closure U ⊆ Kᶜ →
      ShiftedTheory S Δ U → DomainSolver S Δ U C := by
  obtain ⟨a,b,C,ha,hb,hC,hs,hl,hr⟩ := hb
  refine ⟨C,hC,?_⟩
  intro U ho hi hth
  have hu : U ⊆ Kᶜ := subset_closure.trans hi
  have h₁ : DirRegular U a := ⟨ha.continuous,fun x _ => ha x⟩
  have h₂ : DirRegular U b := ⟨hb.continuous,fun x _ => hb x⟩
  have he := S.continuous.mono hi
  have hq : ContinuousOn S.Q (closure U) :=
    fun x hx => (S.smooth x (hi hx)).continuousAt.continuousWithinAt
  have hc : IsCompact (closure U) := isClosed_closure.isCompact
  obtain ⟨m,hM⟩ := hc.bddAbove_image (f := fun x => 2*S.E x*Real.exp (2*b x))
    ((continuousOn_const.mul he).mul (continuousOn_const.mul hb.continuous.continuousOn).rexp)
  let k := max 1 m
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hcont (v : P → ℝ) (hv : DirRegular U v) : ContinuousOn (rhs S.Q S.E k v) (closure U) :=
    (hq.add (continuousOn_const.mul hv.1.continuousOn)).sub
      (he.mul (continuousOn_const.mul hv.1.continuousOn).rexp)
  obtain ⟨A,hA⟩ := hc.bddBelow_image (hcont a h₁)
  obtain ⟨D,hD⟩ := hc.bddAbove_image (hcont b h₂)
  let M := max (max C (k*C)) (max (-A) D)
  have hCM : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hkm : k*C ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hAM : -A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨solve,ι,t,d,ht,hd,hsol,hreg⟩ := hth k hk
  let F := domainRhs S U k
  have lower : a ≤ solve (F a) := by
    refine hm.compare hk h₁ (hsol a h₁).1 (fun x hx => ?_) (fun x hx => ?_)
    · exact (hs x).2.1.trans_eq ((hsol a h₁).2.1 x hx).symm
    · rw [(hsol a h₁).2.2.1 x hx,domainRhs_eq S hx,rhs]
      linarith only [hl x (hu hx)]
  have upper : solve (F b) ≤ b := by
    refine hm.compare hk (hsol b h₂).1 h₂ (fun x hx => ?_) (fun x hx => ?_)
    · exact ((hsol b h₂).2.1 x hx).trans_le (hs x).2.2.1
    · rw [(hsol b h₂).2.2.1 x hx,domainRhs_eq S hx,rhs]
      linarith only [hr x (hu hx)]
  refine ⟨ι,⟨a,b,U.indicator S.Q,U.indicator S.E,k,M,
    fun x => (hs x).2.1.trans (hs x).2.2.1,?_,?_,?_,DirRegular U,h₁,h₂,
    fun _ hv => hv.1.aestronglyMeasurable,?_,solve,fun v hv _ => (hsol v hv).1,
    ?_,lower,upper,t,d,ht,hd,fun v hv _ => (hsol v hv).2.2.2⟩,
    fun x hx => ⟨indicator_of_mem hx _,indicator_of_mem hx _⟩,
    fun x _ => ⟨(hs x).1,(hs x).2.2.2⟩,fun w hw hbw => hreg w hw ⟨C,hbw⟩⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact S.nonneg x (hu hx)
    · rw [indicator_of_not_mem hx]
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hM (mem_image_of_mem _ (subset_closure hx))).trans (le_max_right _ _)
    · rw [indicator_of_not_mem hx,mul_zero,zero_mul]
      exact hk.le
  · intro x
    refine ⟨(neg_le_neg hCM).trans (hs x).1,(hs x).2.2.2.trans hCM,?_⟩
    change -M ≤ domainRhs S U k a x ∧ domainRhs S U k b x ≤ M
    by_cases hx : x ∈ U
    · rw [domainRhs_eq S hx,domainRhs_eq S hx]
      exact ⟨(neg_le.mp hAM).trans (hA (mem_image_of_mem _ (subset_closure hx))),
        (hD (mem_image_of_mem _ (subset_closure hx))).trans hDM⟩
    · rw [domainRhs_out S hx,domainRhs_out S hx]
      exact ⟨by linarith only [hkm,mul_le_mul_of_nonneg_left (hs x).1 hk.le],
        (mul_le_mul_of_nonneg_left (hs x).2.2.2 hk.le).trans hkm⟩
  · intro v hv
    exact (((hcont v hv).mono subset_closure).congr
      (fun _ hx => domainRhs_eq S hx k v)).aestronglyMeasurable ho.measurableSet
  · intro v w hv hw _ _ hle
    refine hm.compare hk (hsol v hv).1 (hsol w hw).1 (fun x hx => ?_) (fun x hx => ?_)
    · exact ((hsol v hv).2.1 x hx).trans_le ((hsol w hw).2.1 x hx).symm.le
    · exact ((hsol v hv).2.2.1 x hx).trans_le ((hle x).trans_eq ((hsol w hw).2.2.1 x hx).symm)

/-- The domain estimates here are uniform for each fixed bound C. The
constant C itself will be supplied by the global barrier construction. -/
structure ShiftedExhaustion (S : Initial B K) (Δ N : Operator) where
  U : ℕ → Set P
  openU : ∀ n, IsOpen (U n)
  inside : ∀ n, closure (U n) ⊆ Kᶜ
  exhausts : ∀ x ∈ Kᶜ, ∀ᶠ n in atTop, x ∈ U n
  maximum : AtMax Δ
  theory : ∀ n, ShiftedTheory S Δ (U n)
  green : ∀ n v, DirichletClass S Δ (U n) v →
    Integrable (fun y => (insideGradient K (U n) N v y)^2) (vol K) ∧
    (∫ y, (insideGradient K (U n) N v y)^2 ∂vol K) =
      -(∫ y : Domain K, Δ v y.val * v y.val ∂vol K)
  estimates : ∀ (C : ℝ), 0 < C → ∀ v : ℕ → P → ℝ,
    (∀ n, DirichletClass S Δ (U n) (v n)) →
    (∀ n, ∀ x ∈ U n, |v n x| ≤ C) → ChartBounds K v

namespace ShiftedExhaustion
variable {N : Operator} (L : ShiftedExhaustion S Δ N)

include L in
theorem linear (hb : Barriers S Δ) : Nonempty (LinearExhaustion S Δ N) := by
  obtain ⟨C,hC,h⟩ := hb.domainSolver L.maximum
  exact ⟨⟨L.U,L.openU,L.inside,L.exhausts,C,hC.le,
    fun n => h _ (L.openU n) (L.inside n) (L.theory n),L.green,L.estimates C hC⟩⟩

include L in
theorem corrected (h : B.atlas.Witness K)
    (solve : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ)
    (hd : JetAction Δ) (hn : JetAction N) : ∃ u, Corrected S Δ N u := by
  obtain ⟨H⟩ := L.linear (S.barriers h solve)
  exact H.corrected h.compact.isClosed hd hn

end ShiftedExhaustion
end Levi.CP2
