import Levi.PenaltyBarrier
import Levi.PenaltyEnergy
import Levi.DampedEquation

/-!
# Smooth approximate solutions with uniform bounds

At each stage both coefficients are multiplied by a continuous mask
vanishing near the deleted set. The extra damping there permits use
of barriers on the full compact projective plane. On a fixed interior
neighborhood, only a vanishing constant damping remains in the tail.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference
open scoped ContDiff Manifold
variable {I : Type*} {B : Boxes P I} {K : Set P}

structure ApproxFamily (S : Initial B K) where
  u : ℕ → P → ℝ
  χ : ℕ → P → ℝ
  C : ℝ
  M : ℝ
  rate : ℕ → ℝ
  rate_zero : Tendsto rate atTop (𝓝 0)
  pos : 0 < C
  bounded : ∀ n x, |u n x| ≤ C
  smooth : ∀ n x, SmoothScalarAt (u n) x
  mask : ∀ n, Mask K (χ n)
  local_eq : ∀ x ∈ Kᶜ, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U,
    χ n y = 1 ∧ |lap (u n) y + S.Q y - S.E y * Real.exp (2*u n y)| ≤ rate n
  energy : ∀ n, let e := fun x => χ n x * ((grad (u n) x)^2 + (1 + S.E x) * (u n x)^2)
                Integrable e fs ∧ (∫ x, e x ∂fs) ≤ M

theorem penalty_sequence (S : Initial B K) (hk : B.atlas.Witness K) :
    Nonempty (ApproxFamily S) := by
  obtain ⟨a,b,C,L,ha,hb,hC,hL,hab,hB⟩ := penalty_barriers S hk
  obtain ⟨χ,hm,hl⟩ := masks hk.compact.isClosed
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hle (n : ℕ) : ε n ≤ 1 := by
    apply div_le_self zero_le_one
    simp
  have hq : ContinuousOn S.Q Kᶜ := fun x hx => (S.smooth x hx).continuousAt.continuousWithinAt
  have hs (n : ℕ) := damped_approx (p := fun x => (1-χ n x)*L + ε n) (he n)
    ((hm n).mul hq) ((hm n).mul S.continuous)
    (((continuous_const.sub (hm n).1).mul continuous_const).add continuous_const)
    (by
      intro x
      by_cases hx : x ∈ K
      · simp [(hm n).zero hx]
      · exact mul_nonneg ((hm n).2.1 x).1 (S.nonneg _ hx))
    (fun x => le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ((hm n).2.1 x).2) hL))
    ha hb (fun x => (hab x).2.1)
    (fun x => (hB _ (hm n) _ (he n) x).1) (fun x => (hB _ (hm n) _ (he n) x).2)
  choose u hu hv using hs
  have hbound (n : ℕ) (x : P) : |u n x| ≤ C :=
    abs_le.mpr ⟨(hab x).1.trans (hv n x).1,(hv n x).2.1.trans (hab x).2.2⟩
  obtain ⟨M,hM⟩ := penalty_energy S hk.compact.isClosed hC
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u,χ,C,M,(fun n => ε n * (1+C)),by simpa only [zero_mul] using ht.mul_const (1+C),
    hC,hbound,hu,hm,?_,fun n => hM (hm n) (hu n) hL (he n) (hle n)
      (hbound n) (fun x => (hv n x).2.2)⟩
  intro x hx
  obtain ⟨U,hU,hU'⟩ := hl x hx
  refine ⟨U,hU,?_⟩
  filter_upwards [hU'] with n hn y hy
  refine ⟨hn y hy,?_⟩
  have hz := (hv n y).2.2
  simp only [hn y hy,one_mul,sub_self,zero_mul,zero_add] at hz
  rw [abs_le]
  have he' := abs_lt.mp hz
  have habs := abs_le.mp (hbound n y)
  constructor <;> nlinarith only [he'.1,he'.2,
    mul_le_mul_of_nonneg_left habs.1 (he n).le,mul_le_mul_of_nonneg_left habs.2 (he n).le]

end Levi.CP2.ConeMetric
