import Levi.ProjectiveBarriers

/-!
# Proposition 4.2, passage to the limit in (4.1) and (4.2)

Inputs are compactness of an exhaustion subsequence, regularity of its
limit and the integrated tests with the Dirichlet solutions. No bound on
the energies uniform in the exhaustion is assumed.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Transverse Levi.Complement
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K}
    {Δ N : Operator} {u : P → ℝ}

structure Exhaustion (S : Initial B K) (Δ N : Operator) (u : P → ℝ) where
  smooth : ∀ x ∈ Kᶜ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u x
  v : ℕ → P → ℝ
  g : ℕ → Domain K → ℝ
  C : ℝ
  pos : 0 ≤ C
  bound : ∀ n, ∀ y : Domain K, |v n y.val| ≤ C
  limit : ∀ x ∈ Kᶜ, Tendsto (fun n => v n x) atTop (𝓝 (u x))
  grad : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (N u y.val))
  lap : ∀ x ∈ Kᶜ, Tendsto (fun n => Δ (v n) x) atTop (𝓝 (Δ u x))
  equation : ∀ x ∈ Kᶜ, ∀ᶠ n in atTop, Δ (v n) x + S.Q x - S.E x * Real.exp (2*v n x) = 0
  finite : ∀ n, Integrable (fun y => energy (g n y) (Real.sqrt (1+S.E y.val)) (v n y.val)) (vol K)
  test : ∀ n, Integrable (fun y => scalarTest (g n y) (S.E y.val) (v n y.val)
    (S.Q y.val - S.E y.val)) (vol K)
  weak : ∀ n, (∫ y, scalarTest (g n y) (S.E y.val) (v n y.val)
    (S.Q y.val - S.E y.val) ∂vol K) ≤ 0

theorem Exhaustion.corrected (H : Exhaustion S Δ N u) (hK : IsClosed K) :
    Corrected S Δ N u := by
  refine ⟨H.smooth,⟨H.C,fun x hx => le_of_tendsto (H.limit x hx).abs
    (Eventually.of_forall fun n => H.bound n ⟨x,hx⟩)⟩,?_,?_⟩
  · intro x hx
    have hv := (H.lap x hx).add_const (S.Q x)
    have ht := hv.sub (((H.limit x hx).const_mul 2).rexp.const_mul (S.E x))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' ((H.equation x hx).mono fun _ h => h.symm))
  · have hm (y : Domain K) : Real.sqrt (1 + S.E y.val) ^ 2 = 1 + S.E y.val :=
      Real.sq_sqrt (add_nonneg zero_le_one (S.nonneg _ y.property))
    have hf := (integrableOn_iff_comap_subtypeVal hK.measurableSet.compl).mp S.forcing
    have he := exhaustion_energy (μ := vol K) (E := fun y => S.E y.val)
      (f := fun y => S.Q y.val - S.E y.val) (m := fun y => Real.sqrt (1 + S.E y.val))
      (uₙ := fun n y => H.v n y.val) (gₙ := H.g) (g := fun y => N u y.val)
      (u := fun y => u y.val) H.pos (fun y => S.nonneg _ y.property) hm hf H.bound H.finite
      H.test H.weak (Eventually.of_forall fun y => ⟨H.limit _ y.property,H.grad y⟩)
    apply (integrableOn_iff_comap_subtypeVal hK.measurableSet.compl).mpr
    exact he.congr (Eventually.of_forall fun y => by
      simp only [energy,mul_pow,hm,Function.comp_apply])

end Levi.CP2
