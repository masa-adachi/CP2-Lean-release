import Levi.InteriorExhaustion

/-!
# Linking linear Dirichlet iteration to the exhaustion argument

The finite-domain inputs are ordered linear solver data and regularity of
bounded weak solutions (including their boundary condition), Green's test
for such representatives, and interior estimates of each fixed order.
No family of nonlinear classical solutions is assumed. The transfer from
an almost-everywhere barrier bound to a pointwise bound uses full support
of the projective measure on the open domains.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Set MeasureTheory Levi.FlowBox Levi.Complement Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K} {Δ N : Operator}

def DirichletClass (S : Initial B K) (Δ : Operator) (U : Set P) (v : P → ℝ) : Prop :=
  Continuous v ∧ (∀ x ∉ U, v x = 0) ∧ ∀ x ∈ U,
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ v x ∧
    Δ v x + S.Q x - S.E x * Real.exp (2 * v x) = 0

def insideGradient (K U : Set P) (N : Operator) (v : P → ℝ) (y : Domain K) :=
  U.indicator (N v) y.val

def DomainSolver (S : Initial B K) (Δ : Operator) (U : Set P) (C : ℝ) : Prop :=
  ∃ (ι : Type) (D : Levi.Dirichlet.Data (fs.restrict U) ι),
    (∀ x ∈ U, D.Q x = S.Q x ∧ D.E x = S.E x) ∧
    (∀ x ∈ U, -C ≤ D.lo x ∧ D.hi x ≤ C) ∧
    ∀ w : P → ℝ, AEStronglyMeasurable w (fs.restrict U) →
      (∀ᵐ x ∂fs.restrict U, |w x| ≤ C) →
      (∀ t : ι, (∫ x in U, w x * D.negLap t x -
        (S.Q x - S.E x * Real.exp (2*w x)) * D.test t x ∂fs) = 0) →
      ∃ v, v =ᵐ[fs.restrict U] w ∧ DirichletClass S Δ U v

/-- The tests may include boundary tests so that regularity up to the
boundary can be inferred from the specified weak formulation. -/
structure LinearExhaustion (S : Initial B K) (Δ N : Operator) where
  U : ℕ → Set P
  openU : ∀ n, IsOpen (U n)
  inside : ∀ n, closure (U n) ⊆ Kᶜ
  exhausts : ∀ x ∈ Kᶜ, ∀ᶠ n in atTop, x ∈ U n
  C : ℝ
  pos : 0 ≤ C
  solver : ∀ n, DomainSolver S Δ (U n) C
  green : ∀ n v, DirichletClass S Δ (U n) v →
    Integrable (fun y => (insideGradient K (U n) N v y)^2) (vol K) ∧
    (∫ y, (insideGradient K (U n) N v y)^2 ∂vol K) =
      -(∫ y : Domain K, Δ v y.val * v y.val ∂vol K)
  estimates : ∀ v : ℕ → P → ℝ, (∀ n, DirichletClass S Δ (U n) (v n)) →
    (∀ n, ∀ x ∈ U n, |v n x| ≤ C) → ChartBounds K v

namespace LinearExhaustion
variable (L : LinearExhaustion S Δ N)

theorem compact (n : ℕ) : IsCompact (closure ((Subtype.val : Domain K → P) ⁻¹' L.U n)) := by
  have hc : IsCompact ((Subtype.val : Domain K → P) ⁻¹' closure (L.U n)) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x,L.inside n hx⟩,rfl⟩)]
    exact isClosed_closure.isCompact
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage continuous_subtype_val))

theorem fixed (n : ℕ) : ∃ v, DirichletClass S Δ (L.U n) v ∧ ∀ x ∈ L.U n, |v x| ≤ L.C := by
  obtain ⟨ι,D,hcoef,hbar,hreg⟩ := L.solver n
  obtain ⟨w,hw,hm,ht⟩ := D.weak_exists
  have hb : ∀ᵐ x ∂fs.restrict (L.U n), |w x| ≤ L.C := by
    filter_upwards [ae_restrict_mem (L.openU n).measurableSet] with x hx
    exact abs_le.mpr ⟨(hbar x hx).1.trans (hw.1 x),(hw.2 x).trans (hbar x hx).2⟩
  have he (t : ι) :
      (∫ x in L.U n, w x * D.negLap t x -
        (S.Q x - S.E x * Real.exp (2*w x)) * D.test t x ∂fs) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (ht t).2
    filter_upwards [ae_restrict_mem (L.openU n).measurableSet] with x hx
    rw [Levi.Dirichlet.Data.weakIntegrand,(hcoef x hx).1,(hcoef x hx).2]
  obtain ⟨v,hv,hc⟩ := hreg w hm hb he
  have hle : (fun x => max |v x| L.C) =ᵐ[fs.restrict (L.U n)] (fun _ => L.C) := by
    filter_upwards [hv,hb] with x hx hx'
    rw [hx,max_eq_right hx']
  have hpoint := Measure.eqOn_open_of_ae_eq hle (L.openU n)
    (hc.1.abs.max continuous_const).continuousOn continuousOn_const
  exact ⟨v,hc,fun _ hx => max_eq_right_iff.mp (hpoint hx)⟩

include L in
theorem family : Nonempty (DirichletFamily S Δ N) := by
  choose v hv hb using L.fixed
  refine ⟨⟨fun n => Subtype.val ⁻¹' L.U n,L.compact,fun y => L.exhausts y.val y.property,
    v,fun n => insideGradient K (L.U n) N (v n),
    fun n => (hv n).1.comp continuous_subtype_val,
    fun n y hy => ⟨(hv n).2.1 y.val hy,indicator_of_not_mem (show y.val ∉ L.U n from hy) (N (v n))⟩,
    fun n y hy => indicator_of_mem (show y.val ∈ L.U n from hy) (N (v n)),fun n y hy => ((hv n).2.2 y.val hy).2,L.C,L.pos,
    fun n y hy => hb n y.val hy,fun n => (L.green n _ (hv n)).1,
    fun n => (L.green n _ (hv n)).2,L.estimates v hv hb⟩⟩

include L in
theorem corrected (hc : IsClosed K) (hd : JetAction Δ) (hn : JetAction N) :
    ∃ u, Corrected S Δ N u := by
  obtain ⟨H⟩ := L.family
  exact H.corrected hc hd hn

end LinearExhaustion
end Levi.CP2
