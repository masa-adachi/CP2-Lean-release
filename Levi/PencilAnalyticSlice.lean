import Levi.PencilAnalyticTransversal
import Levi.PencilAnalyticCurve
import Levi.PencilSubmersionBase
import Levi.Targets

/-!
# Holomorphic submersions from analytic equations and saturation

An extension supplies a regular atlas to which the hypersurface is
saturated. The real analytic curve in each transversal straightens
holomorphically. Composing with the transverse coordinate produces a
scalar holomorphic submersion in the original projective chart.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

variable {M : Set P} {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I}

/-- The atlas version needs saturation and regularity only. -/
theorem AnalyticHypersurface.submersion_of_atlas (h : AnalyticHypersurface M)
    (hB : Presents F B) (hM : B.atlas.RegularCompact M) : SubmersionLeviFlat M := by
  refine ⟨h.nonempty,h.compact,?_⟩
  intro p hp
  obtain ⟨j,hj,t,r,ht,hnt,hr,hz,hnr,he⟩ := h.transversal hB hM hp
  obtain ⟨g,hg,hn,hg'⟩ := straighten_real_curve hr hz hnr
  refine ⟨j,hj,g ∘ t,hg.comp ht,?_,?_⟩
  · rw [fderiv_comp _ hg.differentiableAt ht.differentiableAt]
    intro hzero
    apply hnt
    apply ContinuousLinearMap.ext
    intro a
    have h₁ := DFunLike.congr_fun hzero a
    rw [ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul,ContinuousLinearMap.zero_apply] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hn
  · filter_upwards [he,ht.continuousAt.eventually hg'] with y hy hy'
    exact hy.trans hy'

theorem AnalyticHypersurface.submersion (h : AnalyticHypersurface M)
    (hs : SmoothLeviFlat M) (he : Extends M) : SubmersionLeviFlat M := by
  obtain ⟨_,_,_,_,_,hB,hr,ht⟩ := he
  exact h.submersion_of_atlas hB (hB.smooth_regular_compact hs hr ht)

end Levi.ConePencil
