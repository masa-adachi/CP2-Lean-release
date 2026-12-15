import Levi.FlatEstimate
import Levi.FlatLocalize

/-!
# Interior gradient bound on the punctured cone

Sum the six estimates and localize to a smaller ball. This works for
the operator norm of the derivative with the given product norm.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Metric Topology
open scoped ContDiff

theorem flat_gradient : GradientBound := by
  apply gradient_of_global
  intro r hr
  choose C hC hb using axis_gradient r hr
  have hc : 0 < ∑ i : Ax, C i := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  refine ⟨_,hc,?_⟩
  intro x f M hm hf h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le hm)
  intro v
  have hd : fderiv ℝ f x v =
      ∑ i : Ax, coordA i v • fderiv ℝ f x (unitA i) := by
    simp only [← map_smul,← map_sum,sum_axes]
  rw [hd,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,mul_comm _ ‖v‖,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (coord_le _ _) (hb i x f M hm hf h) (abs_nonneg _) (norm_nonneg _)

end Levi.CP2.ConeMetric
