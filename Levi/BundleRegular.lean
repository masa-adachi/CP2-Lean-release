import Levi.BundleWedge

/-! # Regularity on the punctured cone and affine charts -/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

theorem model_smooth (k : ℝ) {v : Vec} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (model k) v :=
  contDiffAt_const.mul ((weight_smooth v).log (weight_pos hv).ne')

theorem canonical_smooth (k : ℝ) : SmoothOff ∅ (canonical k) :=
  fun _ hv _ => dc_smooth (model_smooth k hv)

theorem chartForm_smooth {a : One Vec} (ha : SmoothOff ∅ a) (i : Fin 3) :
    ContDiff ℝ ∞ (chartForm a i) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    pull_smooth ((rep_analytic i z).contDiffAt.restrict_scalars ℝ)
      (ha _ (rep_ne i z) (by simp))

end Levi.CP2.Bundle
