import Levi.ConeGreen
import Levi.ConeRealChain
import Levi.FSBackground
import Levi.LinearExhaustion

/-!
# Applying a smooth Green test across a Dirichlet boundary

The composition is smooth in the open set. At any point outside it,
continuity and the zero boundary value force the composition to vanish
on a neighborhood. Thus the global chain rule needs only the gradient
restricted to the open set.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K U : Set P} {S : Initial B K}
  {v : P → ℝ} {F g h : ℝ → ℝ}

theorem green_truncation (ho : IsOpen U) (hv : DirichletClass S lap U v)
    (hF : ContDiff ℝ ∞ F) (hz : ∀ᶠ t in 𝓝 (0:ℝ), F t = 0)
    (hg : ∀ t, HasDerivAt F (g t) t) (hh : ∀ t, HasDerivAt g (h t) t)
    (hg0 : g 0 = 0) :
    (∀ x, SmoothScalarAt (F ∘ v) x) ∧
      ∀ x, lap (F ∘ v) x = lap v x * g (v x) + h (v x) * U.indicator (fun y => (grad v y)^2) x := by
  have hi (x : P) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, SmoothScalarAt v y :=
    (ho.eventually_mem hx).mono fun y hy => (hv.2.2 y hy).1
  have he (x : P) (hx : x ∉ U) : F ∘ v =ᶠ[𝓝 x] (fun _ => 0) := by
    have ht : Tendsto v (𝓝 x) (𝓝 0) := by
      rw [← hv.2.1 x hx]
      exact hv.1.continuousAt
    exact ht.eventually hz
  constructor
  · intro x
    by_cases hx : x ∈ U
    · exact (contMDiffAt_iff_contDiffAt.mpr hF.contDiffAt).comp x (hi x hx).self_of_nhds
    · exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (he x hx)
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact lap_real_comp hg hh (hi x hx).self_of_nhds
    · rw [indicator_of_not_mem hx,lap_germ (he x hx),hv.2.1 x hx,hg0,mul_zero,mul_zero,add_zero]
      have h0 : SmoothScalarAt (fun _ => 0) x := contMDiffAt_const
      have heq := lap_add h0 h0
      simp only [add_zero] at heq
      linarith

end Levi.CP2.ConeMetric
