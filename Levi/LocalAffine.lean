import Levi.LocalCovector
import Levi.ProjectiveClosure

/-!
# Holomorphic flow boxes on an arbitrary open subset of the projective plane

The regular locus is the union of the boxes. Both the coordinate maps
and their inverses are holomorphic in the usual affine coordinates.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox
variable {I : Type*} {B : Boxes P I}

structure HolomorphicBoxes (B : Boxes P I) : Prop where
  forward : ∀ i p, p ∈ (B.e i).source → ∀ j, p ∈ (chart j).source →
    AnalyticAt ℂ (B.e i ∘ (chart j).symm) (chart j p)
  inverse : ∀ i p, p ∈ (B.e i).source → ∀ j, p ∈ (chart j).source →
    AnalyticAt ℂ (chart j ∘ (B.e i).symm) (B.e i p)

theorem HolomorphicBoxes.cone (h : HolomorphicBoxes B) : ConeAtlas B := by
  intro i v hv hi
  obtain ⟨j,hj⟩ := chart_cover (point v)
  apply ((h.forward i _ hi j hj).comp (f := chart j ∘ point) (ConeMetric.chart_point hv hj)).congr
  filter_upwards [(continuousAt_point hv).eventually ((chart j).open_source.eventually_mem hj)]
    with w hw
  simp only [Function.comp_apply,(chart j).left_inv hw]

theorem HolomorphicBoxes.lift (h : HolomorphicBoxes B) : LiftedBoxes B :=
  lifted_of_affine h.inverse

end Levi.CP2
