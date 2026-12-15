import Levi.PenaltySequence

/-!
# Passing the masked energy estimate to the limit

Along any convergent subsequence the mask is eventually one at each
point of the complement. It vanishes identically on the deleted set, so
Fatou applies on the entire projective plane even if that set has
positive measure.
-/

namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Transverse

theorem ApproxFamily.corrected {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K}
    (A : ApproxFamily S) (hc : IsClosed K) {φ : ℕ → ℕ} {u : P → ℝ}
    (hφ : StrictMono φ) (hs : ∀ x ∈ Kᶜ, SmoothScalarAt u x)
    (he : ∀ x ∈ Kᶜ, lap u x + S.Q x - S.E x * Real.exp (2*u x) = 0)
    (hv : ∀ x ∈ Kᶜ, Tendsto (fun n => A.u (φ n) x) atTop (𝓝 (u x)))
    (hg : ∀ x ∈ Kᶜ, Tendsto (fun n => grad (A.u (φ n)) x) atTop (𝓝 (grad u x))) :
    Corrected S lap grad u := by
  refine ⟨hs, ⟨A.C,fun x hx => le_of_tendsto (hv x hx).abs
    (Eventually.of_forall fun n => A.bounded (φ n) x)⟩, he, ?_⟩
  let d := fun (n : ℕ) (x : P) =>
    A.χ (φ n) x * ((grad (A.u (φ n)) x)^2 + (1 + S.E x) * (A.u (φ n) x)^2)
  have hn (n : ℕ) (x : P) : 0 ≤ d n x := by
    by_cases hx : x ∈ K
    · simp only [d,(A.mask (φ n)).zero hx,zero_mul,le_refl]
    exact mul_nonneg ((A.mask (φ n)).2.1 x).1 (add_nonneg (sq_nonneg _)
      (mul_nonneg (add_nonneg zero_le_one (S.nonneg x hx)) (sq_nonneg _)))
  apply (integrable_indicator_iff hc.measurableSet.compl).mp
  refine finite_energy_of_limit (d := d) (B := A.M) (fun n => (A.energy (φ n)).1)
    hn (fun n => (A.energy (φ n)).2) (Eventually.of_forall ?_)
  intro x
  by_cases hx : x ∈ Kᶜ
  · rw [indicator_of_mem hx]
    obtain ⟨U,hU,hU'⟩ := A.local_eq x hx
    have ht := ((hg x hx).pow 2).add (((hv x hx).pow 2).const_mul (1 + S.E x))
    apply ht.congr'
    filter_upwards [hφ.tendsto_atTop.eventually hU'] with n hn
    simp only [d,(hn x (mem_of_mem_nhds hU)).1,one_mul]
  · rw [indicator_of_not_mem hx]
    simp only [d,fun n => (A.mask n).zero (not_not.mp hx),zero_mul]
    exact tendsto_const_nhds

end Levi.CP2.ConeMetric
