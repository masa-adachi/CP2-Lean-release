import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Taylor propagation of linear conditions

A fixed linear combination of functions of x is required to lie in a
prescribed submodule. Pulling this condition back to the finite-dimensional
space of coefficients produces a closed subspace. The functions of x need
no regularity and the original submodule need not be closed.
-/
noncomputable section
namespace Levi.CP2.Ten
open Filter Set Metric Topology

variable {X I : Type} [Fintype I]

private def combine (f : I → X → ℂ) : (I → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun c x := ∑ i, c i * f i x
  map_add' a b := by
    funext x
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem poly_identity_radius (P : Submodule ℂ (X → ℂ)) (f : I → X → ℂ) (a : I → ℂ → ℂ)
    {R : ℝ} (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 R))
    (he : ∀ n, (fun x => ∑ i, iteratedDeriv n (a i) 0 * f i x) ∈ P) :
    ∀ t ∈ ball (0:ℂ) R, (fun x => ∑ i, a i t * f i x) ∈ P := by
  intro t ht
  let Q := P.comap (combine f)
  let v := fun (n : ℕ) (i : I) => iteratedDeriv n (a i) 0
  have hv : ∀ n, v n ∈ Q := fun n => he n
  let u := fun n : ℕ => (n.factorial : ℂ)⁻¹ • (t - 0)^n • v n
  have hh : Tendsto (fun N => ∑ n ∈ Finset.range N, u n) atTop
      (𝓝 (fun i => a i t)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp only [Finset.sum_apply,u,v,Pi.smul_apply]
    exact (Complex.hasSum_taylorSeries_on_ball (ha i).differentiableOn ht).tendsto_sum_nat
  change (fun i => a i t) ∈ Q
  apply Q.closed_of_finiteDimensional.mem_of_tendsto hh
  exact Eventually.of_forall fun N =>
    Q.sum_mem (fun n _ => Q.smul_mem _ (Q.smul_mem _ (hv n)))

theorem poly_identity (P : Submodule ℂ (X → ℂ)) (f : I → X → ℂ) (a : I → ℂ → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 2))
    (he : ∀ n, (fun x => ∑ i, iteratedDeriv n (a i) 0 * f i x) ∈ P) :
    ∀ t ∈ ball (0:ℂ) 2, (fun x => ∑ i, a i t * f i x) ∈ P :=
  poly_identity_radius P f a ha he

end Levi.CP2.Ten
