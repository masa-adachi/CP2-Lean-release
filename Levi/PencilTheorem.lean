import Levi.PencilAnalyticConclusion
import Levi.PencilSurfaceRegular
import Levi.PencilAnalyticSlice
import Levi.PencilSubmersion
import Levi.PencilSaturatedTangency
import Levi.RealPlaque

/-!
# The cone metric theorem in projective coordinates

A hypersurface is given by regular real analytic defining functions.
Invariance means saturation by the leaves on the regular locus of
the specified projective foliation. Singular points have empty leaf,
so saturation imposes no condition at a singular point.

The first theorem is the invariant statement of the pencil manuscript.
The last two corollaries also use the separate global extension proof.
-/
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Set

/-- No nonempty compact regular real analytic hypersurface of the complex
projective plane is invariant under a reduced projective foliation. -/
theorem no_invariant_hypersurface {d : ℕ} {F : Form d} {I : Type*}
    {B : Boxes P I} {M : Set P} (hred : F.Reduced) (hB : Presents F B)
    (h : AnalyticHypersurface M) (hs : B.atlas.Saturated M) : False := by
  have hM := h.regular_compact hred hB hs
  have ha := (h.submersion_of_atlas hB hM).analytic
  exact no_invariant_analytic hred ha (saturated_tangency ha hB hM)

/-- In the formulation with holomorphic plaques, global extension
produces the reduced form and its saturated regular atlas. -/
theorem no_real_analytic_levi_flat {M : Set P} (h : AnalyticHypersurface M)
    (hs : SmoothLeviFlat M) : False := by
  obtain ⟨_,_,_,_,hred,hB,hr,ht⟩ := hs.pencil_extension
  exact no_invariant_hypersurface hred hB h (hB.smooth_regular_compact hs hr ht).saturated

/-- Equivalently, the smooth plaque parametrizations may be given
in real coordinates with complex-invariant tangent planes. -/
theorem no_real_analytic_plaques {M : Set P} (h : AnalyticHypersurface M)
    (hs : RealPlaqueLeviFlat M) : False :=
  no_real_analytic_levi_flat h hs.toSmooth

end Levi.ConePencil
