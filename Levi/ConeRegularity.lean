import Levi.ConeResidual
import Levi.GraphBootstrap
import Levi.GraphEquality

/-!
# From the local cone graph to the classical projective equation

On the punctured cone the reaction preserves each finite order of
differentiability of the lifted potential. Bootstrap gives smoothness,
and the graph identity identifies the classical flat Laplacian. The
projective equation follows by multiplying by the positive cone weight.
-/

namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

theorem regular_of_graph {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K}
    {u : P → ℝ} (h : GradientBound) (hc : IsClosed K)
    (hE : ∀ x ∈ Kᶜ, SmoothScalarAt S.E x)
    (H : GraphOn (coneOpen K) (u ∘ point) (fun v => source S v (u (point v)))) :
    (∀ x ∈ Kᶜ, SmoothScalarAt u x) ∧
      ∀ x ∈ Kᶜ, lap u x + S.Q x - S.E x * Real.exp (2*u x) = 0 := by
  have ho := cone_isOpen hc
  have he : ContDiffOn ℝ ∞ (S.E ∘ point) (coneOpen K) :=
    fun _ hv => (smooth_lift hv.1 (hE _ hv.2)).contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ (S.Q ∘ point) (coneOpen K) :=
    fun _ hv => (smooth_lift hv.1 (S.smooth _ hv.2)).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ weight (coneOpen K) :=
    fun v _ => (weight_smooth v).contDiffWithinAt
  have step (n : ℕ) (hu : ContDiffOn ℝ n (u ∘ point) (coneOpen K)) :
      ContDiffOn ℝ n (fun v => source S v (u (point v))) (coneOpen K) := by
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (((he.of_le hn).mul ((contDiffOn_const.mul hu).exp)).sub (hq.of_le hn)).div
      (hw.of_le hn) (fun _ hv => (weight_pos hv.1).ne')
  have hs := H.bootstrap h ho step
  have hu (x : P) (hx : x ∈ Kᶜ) : SmoothScalarAt u x := by
    apply descend_smooth
    intro v hv hp
    exact hs v ⟨hv,by rwa [hp]⟩
  have hz := (step 0 ((H.c1 h ho).of_le (by simp))).continuousOn
  refine ⟨hu,fun x hx => ?_⟩
  have hv : liftP x ∈ coneOpen K := ⟨liftP_ne x,by rwa [point_liftP]⟩
  have hl := cone_lap (liftP_ne x) (hu _ hv.2)
  rw [H.eq ho hs hz hv,source,mul_div_cancel₀ _ (weight_pos (liftP_ne x)).ne',point_liftP] at hl
  linarith only [hl]

end Levi.CP2.ConeMetric
