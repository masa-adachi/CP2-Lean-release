import Levi.ManuscriptExtension
import Levi.RationalSlope
import Levi.RealPlaque

/-!
# Theorem B for smooth Levi-flat hypersurfaces

The collar from HolomorphicCollar and the slope from RationalSlope are
proved separately. The conversion from real plaques to holomorphic
parameters is only needed for the last corollary.
-/
namespace Levi.CP2

namespace Manuscript

/-- Theorem B for the smooth foliated charts of Smooth.lean. -/
theorem theoremB : SmoothNonexistence :=
  theoremB_of_one_slope one_slope_extension

end Manuscript

/-- Original goal in Targets.lean, with no additional geometric hypotheses. -/
theorem smoothNonexistence : SmoothNonexistence := Manuscript.theoremB

theorem noSmoothLeviFlat (K : Set P) : ¬ SmoothLeviFlat K :=
  smoothNonexistence K

/-- Theorem B for smooth real foliated charts whose plaque tangent planes
are invariant under the complex structure. -/
theorem noRealPlaqueLeviFlat (K : Set P) : ¬ RealPlaqueLeviFlat K :=
  fun h => noSmoothLeviFlat K h.toSmooth

end Levi.CP2
