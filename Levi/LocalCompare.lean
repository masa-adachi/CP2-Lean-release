import Levi.LocalCovector

/-!
# Independence of the projective conormal from a box and a lift

The derivative of the transverse change contributes a scalar. Changing
the lift contributes the inverse of its scaling factor. Both are nonzero.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {I : Type*} {B : Boxes P I}

private theorem scaled_coeff (ha : ConeAtlas B) (i j : I) (v : Vec) (hv : v ≠ 0)
    (hi : point v ∈ (B.e i).source) (hj : point v ∈ (B.e j).source)
    (c : ℂ) (hc : c ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ coeffT B j (c • v) = a • coeffT B i v := by
  obtain ⟨φ,hφ,htr⟩ := B.firstIntegral i j (point v) hi hj
  have hne := B.transition_regular hi hj hφ htr
  let T := c • ContinuousLinearMap.id ℂ Vec
  have hti : DifferentiableAt ℂ (B.t i ∘ point) v :=
    (ha.transverse i hv hi).differentiableAt
  have htj : DifferentiableAt ℂ (B.t j ∘ point) (T v) :=
    (ha.transverse j (smul_ne_zero hc hv) (by rwa [point_smul hv hc])).differentiableAt
  have he : (B.t j ∘ point) ∘ T =ᶠ[𝓝 v] φ ∘ (B.t i ∘ point) := by
    filter_upwards [(continuousAt_point hv).tendsto.eventually htr,
      isOpen_ne.mem_nhds hv] with u hu hnu
    change B.t j (point (c • u)) = φ (B.t i (point u))
    rw [point_smul hnu hc]
    exact hu
  have hp : DifferentiableAt ℂ φ ((B.t i ∘ point) v) := hφ.differentiableAt
  have hd := (htj.hasFDerivAt.comp v T.hasFDerivAt).unique
    ((hp.hasDerivAt.comp_hasFDerivAt v hti.hasFDerivAt).congr_of_eventuallyEq he)
  refine ⟨c⁻¹ * deriv φ (B.t i (point v)),mul_ne_zero (inv_ne_zero hc) hne,?_⟩
  funext k
  have hk := DFunLike.congr_fun hd (Pi.single k 1)
  rw [ContinuousLinearMap.comp_apply,show T (Pi.single k 1) = c • (Pi.single k 1 : Vec) from rfl,
    map_smul] at hk
  change c * coeffT B j (c • v) k = deriv φ (B.t i (point v)) * coeffT B i v k at hk
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [← hk,inv_mul_cancel_left₀ hc]

theorem ConeAtlas.coeff_point (ha : ConeAtlas B) (hb : LiftedBoxes B) (i j : I) (v w : Vec)
    (hv : v ≠ 0) (hw : w ≠ 0) (hi : point v ∈ (B.e i).source)
    (hj : point w ∈ (B.e j).source) (he : point v = point w) :
    point (coeffT B i v) = point (coeffT B j w) := by
  rw [point_eq (ha.coeff_ne hb i v hv hi), point_eq (ha.coeff_ne hb j w hw hj)]
  apply (mk_eq_iff _ _).mpr
  have hj' : point v ∈ (B.e j).source := he.symm ▸ hj
  rw [point_eq hv, point_eq hw] at he
  obtain ⟨c,hc,rfl⟩ := (mk_eq_iff hv hw).mp he
  exact scaled_coeff ha i j v hv hi hj' c hc

end Levi.CP2
