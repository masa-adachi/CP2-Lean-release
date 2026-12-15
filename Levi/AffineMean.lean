import Levi.AffineIntegral
import Levi.AffineSymbol
import Levi.AffineFlux
import Levi.FSBackground

/-!
# Vanishing mean for a scalar supported in a single affine chart

After changing variables the density times the projective Laplacian
equals the real divergence of the compactly supported affine flux.
This argument is independent of the Poisson problem.
-/

namespace Levi.CP2.ConeMetric
open MeasureTheory Levi.Reference Levi.Transverse.Plaque

theorem affine_lap_mean (i : Fin 3) {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x)
    (hs : tsupport f ⊆ (chart i).source) : (∫ x, lap f x ∂fs) = 0 := by
  have hc : Continuous (lap f) :=
    continuous_iff_continuousAt.mpr fun x => (lap_smooth (hf x)).continuousAt
  rw [affine_integral i hc]
  simp_rw [← affine_div i hf]
  exact divFlux_integral_zero (affine_symbol_smooth i) (affine_pull i hf) (affine_compact i hs)

end Levi.CP2.ConeMetric
