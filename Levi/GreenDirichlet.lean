import Levi.GreenProduct
import Levi.GreenProfile
import Levi.GreenLimit
import Levi.GreenTruncation

/-!
# Green's formula for a bounded interior domain

The solution is continuous after extension by zero and is smooth in the
open domain. We do not assume a differentiable extension to its boundary.
Each truncated potential is globally smooth. Its Laplacian has integral
zero, and the truncation limit gives finiteness of the energy along with
the Green identity.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold

theorem green_fs {I : Type*} {B : Boxes P I} {K U : Set P} {S : Initial B K} {v : P → ℝ}
    (hc : IsClosed K)
    (ho : IsOpen U) (hi : closure U ⊆ Kᶜ) (hv : DirichletClass S lap U v) :
    Integrable (U.indicator (fun x => (grad v x)^2)) fs ∧
      (∫ x, U.indicator (fun y => (grad v y)^2) x ∂fs) = -(∫ x, lap v x * v x ∂fs) := by
  obtain ⟨F,g,h,hF,hz,hg,hh,hb,hl,gb,gl⟩ := green_profiles
  let A := U.indicator (fun y => (grad v y)^2)
  have hn (x : P) : 0 ≤ A x := by
    by_cases hx : x ∈ U
    · rw [show A x = (grad v x)^2 from indicator_of_mem hx _]
      exact sq_nonneg _
    · exact (indicator_of_not_mem hx _).ge
  have h₀ : Integrable (fun x => lap v x * v x) fs :=
    dirichlet_product_integrable hc hi hv (g := id) continuous_id rfl
  have hg₀ (n : ℕ) : g n 0 = 0 := by
    simpa only [abs_zero,abs_nonpos_iff] using gb n 0
  have h₁ (n : ℕ) : Integrable (fun x => lap v x * g n (v x)) fs :=
    dirichlet_product_integrable hc hi hv
      (continuous_iff_continuousAt.mpr fun t => (hh n t).continuousAt) (hg₀ n)
  have h₂ (n : ℕ) : Integrable (fun x => h n (v x) * A x) fs ∧
      (∫ x, h n (v x) * A x ∂fs) = -(∫ x, lap v x * g n (v x) ∂fs) := by
    obtain ⟨hs,he⟩ := green_truncation ho hv (hF n) (hz n) (hg n) (hh n) (hg₀ n)
    exact truncation_integral hs (h₁ n) he
  exact green_limit (dirichlet_energy_measurable ho hv) hn (dirichlet_energy_zero ho hv)
    h₀ hb hl gb gl h₁ (fun n => (h₂ n).1) (fun n => (h₂ n).2)

end Levi.CP2.ConeMetric
