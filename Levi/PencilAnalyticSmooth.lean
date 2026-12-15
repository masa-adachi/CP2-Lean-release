import Levi.PencilAnalyticPatch

/-!
# Holomorphic flattenings give smooth Levi-flat charts

Use the second holomorphic coordinate along the complex plaques.
The real and imaginary parts of the first coordinate give the two
real parameters of a smooth ambient chart.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set
open scoped ContDiff

variable {M : Set P} {p : P}

namespace AnalyticPatch

private def coordinates : (ℂ × ℝ × ℝ) ≃L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ (ℝ × ℝ)).trans
    (Complex.equivRealProdCLM.symm.prod (ContinuousLinearEquiv.refl ℝ ℂ))

private theorem transverse (y : ℂ × ℝ × ℝ) :
    (coordinates y).1.im = y.2.2 :=
  Complex.equivRealProdCLM_symm_apply_im y.2

/-- The chosen smooth charts retain the original holomorphic plaques. -/
def smoothPatch (A : AnalyticPatch M p) : SmoothPatch M p where
  e := coordinates.toHomeomorph.toPartialHomeomorph.trans A.e
  src := ⟨Set.mem_univ _,show coordinates 0 ∈ A.e.source by rw [map_zero]; exact A.src⟩
  center := by
    change A.e (coordinates 0) = p
    rw [map_zero,A.center]
  smooth := by
    intro y hy i hi
    obtain ⟨ha,hb⟩ := A.hol (coordinates y) hy.2 i hi
    exact ⟨(ha.contDiffAt.restrict_scalars ℝ).comp y coordinates.contDiff.contDiffAt,
      coordinates.symm.contDiff.contDiffAt.comp _ (hb.contDiffAt.restrict_scalars ℝ)⟩
  flat := by
    intro y hy
    exact (A.flat (coordinates y) hy.2).trans (by rw [transverse])
  hol := by
    intro z s hz i hi
    have ha := (A.hol (coordinates (z,s,0)) hz.2 i hi).1
    have hg : AnalyticAt ℂ (fun w : ℂ => coordinates (w,s,0)) z := by
      change AnalyticAt ℂ (fun w : ℂ => (Complex.equivRealProdCLM.symm (s,0),w)) z
      exact analyticAt_const.prod analyticAt_id
    exact ha.comp (f := fun w : ℂ => coordinates (w,s,0)) hg

end AnalyticPatch

theorem AnalyticLeviFlat.smooth (h : AnalyticLeviFlat M) : SmoothLeviFlat M :=
  ⟨h.nonempty,h.compact,fun p hp => (h.patches p hp).map AnalyticPatch.smoothPatch⟩

end Levi.ConePencil
