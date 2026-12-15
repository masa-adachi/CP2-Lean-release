import Levi.PencilSurfaceKernel
import Levi.PencilComplexCovector

/-!
# A real analytic conormal relation across singularities

The complex-linear part of the defining differential gives a nonzero
real analytic covector. On regular plaques its wedge with the affine
foliation form vanishes by saturation. At a singularity the form itself
vanishes, so the relation holds throughout the real hypersurface.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

theorem defining_tangent {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I}
    {M : Set P} {r : ℂ × ℂ → ℝ} {i : Fin 3} {p : ℂ × ℂ}
    (hB : Presents F B) (hM : B.atlas.Saturated M)
    (hr : AnalyticAt ℝ r p) (hn : fderiv ℝ r p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, (chart i).symm z ∈ M ↔ r z = 0) :
    ∃ u v : ℂ × ℂ → ℂ, AnalyticAt ℝ u p ∧ AnalyticAt ℝ v p ∧
      (u p ≠ 0 ∨ v p ≠ 0) ∧ ∀ᶠ z in 𝓝 p, r z = 0 →
        F.A (rep i z) (i+1) * v z = F.A (rep i z) (i+2) * u z := by
  obtain ⟨u,v,hu,hv,hn',h⟩ := complexCovector hr hn
  refine ⟨u,v,hu,hv,hn',?_⟩
  filter_upwards [hr.eventually_analyticAt,he.eventually_nhds] with z hz he' hzero
  by_cases ha : F.A (rep i z) = 0
  · simp [ha]
  let e := (F.A (rep i z) (i+2),-F.A (rep i z) (i+1))
  have hd (e : ℂ × ℂ) := defining_kernel (e := e) hB hM hz.differentiableAt he' hzero ha
  have hx := h z e (hd e (by dsimp [e]; ring))
    (hd (Complex.I • e) (by simp [e]; ring))
  dsimp [e] at hx
  linear_combination -hx

end Levi.ConePencil
