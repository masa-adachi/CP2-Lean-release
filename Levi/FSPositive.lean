import Levi.Reference

/-!
# Full support of the projective volume

Although the line at infinity has zero mass, every neighbourhood of
one of its points contains a nonempty open subset of the affine chart.
-/

noncomputable section
namespace Levi.Reference
open Levi.CP2 Levi.LocalStokes MeasureTheory Set Filter Topology

theorem mk_mem_range_affine {v : Vec} (hv : v ≠ 0) (h : v 0 ≠ 0) :
    mk v hv ∈ range affine := by
  let w := (v 0)⁻¹ • v
  let x : E := ![(w 1).re, (w 1).im, (w 2).re, (w 2).im]
  refine ⟨x,Eq.symm ((mk_eq_iff hv (lift_ne x)).mpr ⟨(v 0)⁻¹,inv_ne_zero h,?_⟩)⟩
  funext i
  fin_cases i
  · exact (inv_mul_cancel₀ h).symm
  · rfl
  · rfl

theorem affine_denseRange : DenseRange affine := by
  intro p
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  by_cases h : v 0 ≠ 0
  · exact subset_closure (mk_mem_range_affine hv h)
  have he : v 0 = 0 := not_not.mp h
  let w := fun t : ℂ => ![t,v 1,v 2]
  have hw : w 0 = v := by
    funext i
    fin_cases i
    · exact he.symm
    · rfl
    · rfl
  have hc : Continuous w := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  apply mem_closure_iff.mpr
  intro U hU hp
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have ht : Tendsto (fun t => proj (w t)) (𝓝[≠] (0 : ℂ)) (𝓝 (proj v)) :=
    (continuousAt_proj hv).tendsto.comp (by rw [← hw]; exact hc.continuousAt.continuousWithinAt)
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℂ), proj (w t) ∈ V :=
    ht.eventually (hV.mem_nhds hp)
  obtain ⟨t,ht',htV⟩ := (eventually_mem_nhdsWithin.and hmem).exists
  have h0 : w t 0 ≠ 0 := ht'
  exact ⟨mk (w t) (nonzero_of_coord h0),htV,mk_mem_range_affine _ h0⟩

instance affineMeasure_isOpenPos : affineMeasure.IsOpenPosMeasure := by
  have ha : volume ≪ affineMeasure := withDensity_absolutelyContinuous'
    rho_continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (rho_pos x)).ne')
  exact ha.isOpenPosMeasure

instance fs_isOpenPos : fs.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  rw [fs, Measure.map_apply affine_continuous.measurable hU.measurableSet]
  exact (hU.preimage affine_continuous).measure_ne_zero affineMeasure
    (affine_denseRange.exists_mem_open hU hne)

end Levi.Reference
