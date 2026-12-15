import Levi.ConeGreen
import Levi.ConeLevel
import Levi.ConeRealChain

/-!
# Continuous products and measurable energy on a Dirichlet domain

The equation replaces the Laplacian by a continuous function throughout
the complement whenever the multiplier vanishes on the zero level. The
product is zero in a neighborhood of the deleted set. This does not
require the Laplacian of the zero extension to be continuous at the
boundary.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K U : Set P} {S : Initial B K} {v : P → ℝ}

theorem dirichlet_product (hc : IsClosed K) (hi : closure U ⊆ Kᶜ)
    (hv : DirichletClass S lap U v) {g : ℝ → ℝ} (hg : Continuous g) (hz : g 0 = 0) :
    Continuous (fun x => lap v x * g (v x)) := by
  have he : (fun x => lap v x * g (v x)) =
      fun x => (S.E x * Real.exp (2 * v x) - S.Q x) * g (v x) := by
    funext x
    by_cases hx : x ∈ U
    · exact congrArg (fun t => t * g (v x))
        (show lap v x = S.E x * Real.exp (2 * v x) - S.Q x by
          linarith only [(hv.2.2 x hx).2])
    · rw [hv.2.1 x hx,hz,mul_zero,mul_zero]
  rw [he]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ closure U
  · have he' := S.continuous.continuousAt (hc.isOpen_compl.mem_nhds (hi hx))
    have hq := (S.smooth x (hi hx)).continuousAt
    exact ((he'.mul ((continuous_const.mul hv.1).rexp.continuousAt)).sub hq).mul
      (hg.comp hv.1).continuousAt
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    rw [hv.2.1 y (fun h => hy (subset_closure h)),hz,mul_zero]

theorem dirichlet_product_integrable (hc : IsClosed K) (hi : closure U ⊆ Kᶜ)
    (hv : DirichletClass S lap U v) {g : ℝ → ℝ} (hg : Continuous g) (hz : g 0 = 0) :
    Integrable (fun x => lap v x * g (v x)) fs :=
  (dirichlet_product hc hi hv hg hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem dirichlet_energy_measurable (ho : IsOpen U) (hv : DirichletClass S lap U v) :
    AEStronglyMeasurable (U.indicator (fun x => (grad v x)^2)) fs := by
  have hh : ContinuousOn (fun x => (grad v x)^2) U :=
    fun x hx => ((grad_cont (hv.2.2 x hx).1).pow 2).continuousWithinAt
  exact (aestronglyMeasurable_indicator_iff ho.measurableSet).mpr
    (hh.aestronglyMeasurable ho.measurableSet)

theorem dirichlet_energy_zero (ho : IsOpen U) (hv : DirichletClass S lap U v) :
    ∀ᵐ x ∂fs, v x = 0 → U.indicator (fun y => (grad v y)^2) x = 0 := by
  filter_upwards [grad_zero_ae ho (f := v) (fun x hx => (hv.2.2 x hx).1)] with x hx hz
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,hx hu hz]
    norm_num
  · exact indicator_of_not_mem hu _

theorem truncation_integral {w D A : P → ℝ}
    (hw : ∀ x, SmoothScalarAt w x)
    (hd : Integrable D fs) (he : ∀ x, lap w x = D x + A x) :
    Integrable A fs ∧ (∫ x, A x ∂fs) = -(∫ x, D x ∂fs) := by
  have hc : Continuous (lap w) :=
    continuous_iff_continuousAt.mpr fun x => (lap_global_smooth hw x).continuousAt
  have hi := hc.integrable_of_hasCompactSupport (μ := fs) (HasCompactSupport.of_compactSpace _)
  have ha : A = fun x => lap w x - D x := by
    funext x
    rw [he,add_sub_cancel_left]
  rw [ha]
  refine ⟨hi.sub hd,?_⟩
  rw [integral_sub hi hd,fs_mean hw,zero_sub]

end Levi.CP2.ConeMetric
