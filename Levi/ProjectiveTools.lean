import Levi.ProjectiveFoliation
import Levi.Affine

/-!
# Representatives and affine coordinates on the projective plane

The choice of representative is purely set-theoretic. Analytic statements
use the projection in coordinates on the punctured cone. These basic facts
are shared by the metric, local foliation, and extension arguments.
-/
noncomputable section
namespace Levi.CP2
open Filter Topology

/-- Nonzero scalar multiplication preserves the projective point. -/
theorem point_smul {v : Vec} {c : ℂ} (hv : v ≠ 0) (hc : c ≠ 0) :
    point (c • v) = point v := by
  rw [point_eq (smul_ne_zero hc hv), point_eq hv, eq_comm]
  exact (mk_eq_iff _ _).mpr ⟨c, hc, rfl⟩

namespace ConeMetric

/-- A representative for evaluation only. No continuity is asserted. -/
def liftP (x : P) : Vec := (mk_surjective x).choose

theorem liftP_ne (x : P) : liftP x ≠ 0 := (mk_surjective x).choose_spec.choose

@[simp] theorem point_liftP (x : P) : point (liftP x) = x :=
  (point_eq (liftP_ne x)).trans (mk_surjective x).choose_spec.choose_spec

variable {v : Vec}

theorem liftP_smul (hv : v ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ liftP (point v) = c • v := by
  apply (mk_eq_iff hv (liftP_ne (point v))).mp
  rw [← point_eq (liftP_ne _), point_liftP, point_eq hv]

/-- The affine chart of the projection is analytic at every admissible lift. -/
theorem chart_point {i : Fin 3} (hv : v ≠ 0) (hi : point v ∈ (chart i).source) :
    AnalyticAt ℂ (chart i ∘ point) v := by
  have h : v i ≠ 0 := (chart_mem_iff hv).mp (by rwa [← point_eq hv])
  have a (j : Fin 3) : AnalyticAt ℂ (fun w : Vec => w j) v :=
    (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _
  apply (((a (i+1)).div (a i) h).prod ((a (i+2)).div (a i) h)).congr
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw
  simp only [Function.comp_apply,point_eq (show w ≠ 0 from hw),chart_mk,Pi.div_apply]

end ConeMetric
end Levi.CP2
