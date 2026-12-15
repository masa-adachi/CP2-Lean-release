import Levi.LinearExhaustion

/-!
# Green's identity on the open complement

Both integrands in the identity for the zero extension vanish off the
Dirichlet domain. Restricting them to the complement of the closed set
therefore preserves their integrals.
-/
namespace Levi.CP2
open Set MeasureTheory Levi.FlowBox Levi.Complement Levi.Applications Levi.Reference

theorem transfer_green {I : Type*} {B : Boxes P I} {K U : Set P} {S : Initial B K}
    {v : P → ℝ} {Δ N : Operator} (hc : IsClosed K) (hi : closure U ⊆ Kᶜ)
    (hv : DirichletClass S Δ U v)
    (hg : Integrable (U.indicator (fun x => (N v x)^2)) fs ∧
      (∫ x, U.indicator (fun y => (N v y)^2) x ∂fs) = -(∫ x, Δ v x * v x ∂fs)) :
    Integrable (fun y => (insideGradient K U N v y)^2) (vol K) ∧
    (∫ y, (insideGradient K U N v y)^2 ∂vol K) =
      -(∫ y : Domain K, Δ v y.val * v y.val ∂vol K) := by
  let e := U.indicator (fun x => (N v x)^2)
  have he : (fun y => (insideGradient K U N v y)^2) = fun y : Domain K => e y.val := by
    funext y
    by_cases hy : y.val ∈ U <;> simp [insideGradient, e, hy]
  have restrict (f : P → ℝ) (hf : ∀ x ∉ U, f x = 0) :
      (∫ y : Domain K, f y.val ∂vol K) = ∫ x, f x ∂fs := by
    rw [vol, outside, integral_subtype_comap hc.measurableSet.compl f]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hf x (fun h => hx (hi (subset_closure h))))
  rw [he]
  refine ⟨(integrableOn_iff_comap_subtypeVal hc.measurableSet.compl).mp hg.1.integrableOn, ?_⟩
  rw [restrict e (fun _ hx => indicator_of_not_mem hx _),
    restrict (fun x => Δ v x * v x) (fun x hx => by simp only [hv.2.1 x hx, mul_zero])]
  exact hg.2

end Levi.CP2
