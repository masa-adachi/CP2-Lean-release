import Levi.FSMeanPartition
import Levi.AffineMean

/-!
# Vanishing mean of the Fubini–Study Laplacian

Apply the affine divergence identity to the three summands of a smooth
partition of unity on the projective plane.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open MeasureTheory Levi.Reference

theorem fs_mean {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x) :
    (∫ x, lap f x ∂fs) = 0 :=
  fs_mean_of_affine (fun i _ hg hs => affine_lap_mean i hg hs) hf

end Levi.CP2.ConeMetric
