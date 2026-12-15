import Levi.PencilSurfaceIdentity
import Levi.PencilSurfacePatch
import Levi.PencilSurfaceTangent
import Levi.PencilDefining

/-!
# An invariant real analytic hypersurface avoids the singular locus

At a point of the hypersurface complexify a totally real two-dimensional
slice in it. On the real parameters, saturation gives proportionality
of the affine foliation form and the complex conormal. Complexifying the
two conormal coefficients extends this relation. Since one coefficient
is a unit, a singularity would contradict isolatedness.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

variable {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {M : Set P}

private theorem extend_on_slice {x : ℂ × ℂ} {L : ℂ × ℂ → ℂ × ℂ}
    (hl : AnalyticAt ℂ L 0) (h₀ : L 0 = x)
    {a : ℂ × ℂ → ℂ} (ha : AnalyticAt ℝ a x) :
    ∃ u : ℂ × ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = a x ∧
      ∀ᶠ t : ℝ × ℝ in 𝓝 0, u (t.1,t.2) = a (L (t.1,t.2)) := by
  have hc : AnalyticAt ℝ (fun t : ℝ × ℝ => ((t.1 : ℂ),(t.2 : ℂ))) 0 :=
    (Complex.ofRealCLM.analyticAt _ |>.comp analyticAt_fst).prod
      (Complex.ofRealCLM.analyticAt _ |>.comp analyticAt_snd)
  have ha' : AnalyticAt ℝ (a ∘ L) 0 :=
    (show AnalyticAt ℝ a (L 0) by rwa [h₀]).comp (hl.restrictScalars (𝕜 := ℝ))
  obtain ⟨u,hu,he⟩ := real_surface_extension
    ((show AnalyticAt ℝ (a ∘ L) (((0:ℝ) : ℂ),((0:ℝ) : ℂ)) by simpa using ha').comp (f := fun t : ℝ × ℝ => ((t.1 : ℂ),(t.2 : ℂ))) hc)
  exact ⟨u,hu,by simpa [h₀] using he.self_of_nhds,he⟩

/-- No smooth Levi foliation, first integral along M, or avoidance of
singularities occurs among the hypotheses. -/
theorem AnalyticHypersurface.regular_compact (h : AnalyticHypersurface M)
    (hred : F.Reduced) (hB : Presents F B) (hs : B.atlas.Saturated M) :
    B.atlas.RegularCompact M := by
  refine ⟨h.nonempty,h.compact,?_,hs⟩
  intro p hp
  obtain ⟨i,hi,r,hr,hn,he⟩ := h.defining p hp
  have hz := he.self_of_nhds.mp (by rwa [(chart i).left_inv hi])
  obtain ⟨a,b,ha,hb,hne,ht⟩ := defining_tangent hB hs hr hn he
  obtain ⟨L,hl,h₀,hr',hi'⟩ := real_surface_patch hr hz hn
  obtain ⟨u,hu,hu₀,hu'⟩ := extend_on_slice hl h₀ ha
  obtain ⟨v,hv,hv₀,hv'⟩ := extend_on_slice hl h₀ hb
  have hc : Tendsto (fun t : ℝ × ℝ => L (t.1,t.2)) (𝓝 0) (𝓝 (chart i p)) := by
    rw [← h₀]
    exact hl.continuousAt.tendsto.comp
      (show Tendsto (fun t : ℝ × ℝ => ((t.1 : ℂ),(t.2 : ℂ))) (𝓝 0) (𝓝 0) by
        simpa using (((Complex.continuous_ofReal.comp continuous_fst).prodMk
          (Complex.continuous_ofReal.comp continuous_snd)).tendsto (0:ℝ × ℝ)))
  suffices B.atlas.regular ((chart i).symm (L 0)) by
    rwa [h₀,(chart i).left_inv hi] at this
  refine regular_from_surface hB hred hl (by rwa [h₀]) hu hv (by rwa [hu₀,hv₀]) ?_
  filter_upwards [hc.eventually ht,hr',hu',hv'] with t h₁ h₂ h₃ h₄
  rw [h₃,h₄]
  exact h₁ h₂

end Levi.ConePencil
