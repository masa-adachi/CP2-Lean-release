import Levi.Source
import Levi.FSPositive

/-!
# Scalar barriers on the projective plane

This specializes the manifold construction to the actual CP² charts and
the measure whose mass is evaluated in FSMass. The input estimates are
local. The linear Poisson solver and the global limit estimates remain
independent mathematical requirements.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P}

structure Initial (B : Boxes P I) (K : Set P) where
  Q : P → ℝ
  E : P → ℝ
  smooth : ∀ x ∈ Kᶜ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ Q x
  continuous : ContinuousOn E Kᶜ
  nonneg : ∀ x ∈ Kᶜ, 0 ≤ E x
  growth : Tendsto E (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop
  ratio : Tendsto (fun x => Q x / E x) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1)
  forcing : IntegrableOn (fun x => ((Q x - E x) / Real.sqrt (1 + E x))^2) Kᶜ fs
  comparison : ∀ i, ∀ p ∈ B.atlas.trace K i, Nonempty (SourceBox B K E i p)

abbrev Operator := (P → ℝ) → P → ℝ

def Barriers (S : Initial B K) (Δ : Operator) : Prop :=
  ∃ (u v : P → ℝ) (C : ℝ), ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u ∧
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ v ∧ 0 < C ∧
    (∀ x, -C ≤ u x ∧ u x ≤ 0 ∧ 0 ≤ v x ∧ v x ≤ C) ∧
    (∀ x ∈ Kᶜ, 0 ≤ Δ u x + S.Q x - S.E x * Real.exp (2 * u x)) ∧
    (∀ x ∈ Kᶜ, Δ v x + S.Q x - S.E x * Real.exp (2 * v x) ≤ 0)

theorem Initial.comparison_bound (S : Initial B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, S.E x - 2*S.Q x ≤ C := by
  have hc : ContinuousOn S.Q Kᶜ :=
    fun x hx => (S.smooth x hx).continuousAt.continuousWithinAt
  apply bound_from_collar (C := 0) (S.continuous.sub (continuousOn_const.mul hc))
  apply eventually_inf_principal.mp
  filter_upwards [S.growth.eventually (eventually_gt_atTop 0),
    S.ratio.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with x h₁ h₂
  have h : 1/2 < S.Q x / S.E x := h₂
  linarith only [(lt_div_iff₀ h₁).mp h]

theorem Initial.nonintegrable (S : Initial B K) (h : B.atlas.Witness K) :
    ¬ IntegrableOn S.Q Kᶜ fs := by
  obtain ⟨C,_,hC⟩ := S.comparison_bound
  intro hq
  apply source_not_integrable h S.comparison
  have hi : Integrable (fun x => C + 2*S.Q x) (fs.restrict Kᶜ) :=
    (integrable_const C).add (hq.integrable.const_mul 2)
  apply hi.mono' (S.continuous.aestronglyMeasurable h.compact.isClosed.measurableSet.compl)
  filter_upwards [ae_restrict_mem h.compact.isClosed.measurableSet.compl] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (S.nonneg x hx)]
  linarith only [hC x hx]

/-- Both clauses of the final assertion of Lemma 4.1. -/
theorem Initial.source_mass (S : Initial B K) (h : B.atlas.Witness K) :
    (∫⁻ x in Kᶜ, ENNReal.ofReal (S.Q x) ∂fs) = ⊤ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, -C ≤ S.Q x := by
  obtain ⟨C,hC,hb⟩ := S.comparison_bound
  have hl (x : P) (hx : x ∈ Kᶜ) : -C ≤ S.Q x := by linarith [hb x hx,S.nonneg x hx]
  refine ⟨?_,C,hC,hl⟩
  by_contra hn
  have hm := h.compact.isClosed.measurableSet.compl
  have hc : ContinuousOn S.Q Kᶜ :=
    fun x hx => (S.smooth x hx).continuousAt.continuousWithinAt
  have hi : Integrable (fun x => max (S.Q x) 0) (fs.restrict Kᶜ) := by
    have hp : ContinuousOn (fun x => max (S.Q x) 0) Kᶜ := hc.sup continuousOn_const
    refine ⟨hp.aestronglyMeasurable hm,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun x => max (S.Q x) 0)
      (Eventually.of_forall fun _ => le_max_right _ _)]
    have eq (x : P) : ENNReal.ofReal (max (S.Q x) 0) = ENNReal.ofReal (S.Q x) := by
      rcases le_total 0 (S.Q x) with ha|ha
      · rw [max_eq_left ha]
      · rw [max_eq_right ha,ENNReal.ofReal_zero,ENNReal.ofReal_of_nonpos ha]
    simp_rw [eq]
    exact lt_top_iff_ne_top.mpr hn
  apply S.nonintegrable h
  apply (hi.add (integrable_const C)).mono' (hc.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with x hx
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hl x hx,le_max_right (S.Q x) 0],
    by linarith [le_max_left (S.Q x) 0]⟩

theorem Initial.barriers (S : Initial B K) (h : B.atlas.Witness K)
    {Δ : Operator} (solve : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ) :
    Barriers S Δ :=
  paired_barriers h.compact.isClosed S.smooth S.continuous S.nonneg S.growth S.ratio
    (S.nonintegrable h) solve

/-- Existence with the two energy estimates in Proposition 4.2.
Only functions on the open complement must be regular there. The values
on K are irrelevant. N is the length assigned to the real gradient by
the metric. This is a statement of the remaining PDE task. -/
def Corrected (S : Initial B K) (Δ : Operator) (N : Operator) (u : P → ℝ) : Prop :=
  (∀ x ∈ Kᶜ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u x) ∧
  (∃ C : ℝ, ∀ x ∈ Kᶜ, |u x| ≤ C) ∧
  (∀ x ∈ Kᶜ, Δ u x + S.Q x - S.E x * Real.exp (2 * u x) = 0) ∧
  IntegrableOn (fun x => (N u x)^2 + (1 + S.E x) * (u x)^2) Kᶜ fs

end Levi.CP2
