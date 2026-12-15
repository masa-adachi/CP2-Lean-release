import Levi

/-!
# A noncompact Levi-flat hypersurface

In the first affine chart the equation is Im w = 0. The leaves are
horizontal complex lines. We construct a centered real patch at every
point and verify noncompactness by projection to the first coordinate.
-/
noncomputable section
namespace Levi.CP2.Examples
open Set
open scoped ContDiff

def affineFlat : Set P :=
  {p | p ∈ (chart 0).source ∧ (chart 0 p).2.im = 0}

private def R : (ℂ × ℝ × ℝ) ≃L[ℝ] D₂ :=
  ((LinearEquiv.refl ℝ ℂ).prodCongr Complex.equivRealProdCLM.symm.toLinearEquiv).toContinuousLinearEquiv

private def shift (p : P) : (ℂ × ℝ × ℝ) ≃ₜ D₂ :=
  R.toHomeomorph.trans (Homeomorph.subRight (chart 0 p)).symm

private theorem overlap (z : D₂) (i : Fin 3)
    (hi : (chart 0).symm z ∈ (chart i).source) :
    AnalyticAt ℂ (chart i ∘ (chart 0).symm) z := by
  have h := chart_transition 0 i _ ((chart 0).map_target (mem_univ _)) hi
  rwa [(chart 0).right_inv (mem_univ _)] at h

def affinePatch (p : P) (hp : p ∈ affineFlat) : RealPlaquePatch affineFlat p where
  e := (shift p).toPartialHomeomorph.trans (chart 0).symm
  src := ⟨mem_univ _,mem_univ _⟩
  center := by
    change (chart 0).symm (R 0 + chart 0 p) = p
    rw [map_zero,zero_add,(chart 0).left_inv hp.1]
  smooth := by
    intro y _ i hi
    have ha : ContDiff ℝ ∞ (shift p) := R.contDiff.add contDiff_const
    have hb : ContDiff ℝ ∞ (shift p).symm :=
      R.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    have h := overlap (shift p y) i hi
    have h' := chart_transition i 0 _ hi
      ((chart 0).map_target (show shift p y ∈ (chart 0).target from mem_univ _))
    exact ⟨((h.contDiffAt (n := ∞)).restrict_scalars ℝ).comp y ha.contDiffAt,
      hb.contDiffAt.comp _ ((h'.contDiffAt (n := ∞)).restrict_scalars ℝ)⟩
  flat := by
    intro y _
    have hz : (chart 0).symm (shift p y) ∈ (chart 0).source :=
      (chart 0).map_target (mem_univ _)
    change ((chart 0).symm (shift p y) ∈ (chart 0).source ∧ (chart 0 ((chart 0).symm (shift p y))).2.im = 0) ↔ _
    rw [(chart 0).right_inv (mem_univ _),and_iff_right hz]
    change (Complex.equivRealProdCLM.symm y.2 + (chart 0 p).2).im = 0 ↔ _
    simp [Complex.equivRealProdCLM_symm_apply,hp.2]
  invariant := by
    intro z s _ i hi v
    let f := fun u : ℂ => shift p (u,s,0)
    have hf : DifferentiableAt ℂ f z :=
      (differentiableAt_id.prodMk (differentiableAt_const
        (Complex.equivRealProdCLM.symm (s,0)))).add_const (chart 0 p)
    have hd := (overlap (f z) i hi).differentiableAt.comp (f := f) z hf
    refine ⟨Complex.I • v,?_⟩
    change fderiv ℝ ((chart i ∘ (chart 0).symm) ∘ f) z _ =
      Complex.I • fderiv ℝ ((chart i ∘ (chart 0).symm) ∘ f) z v
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ ((chart i ∘ (chart 0).symm) ∘ f) z) _ _

theorem affineFlat_nonempty : affineFlat.Nonempty := by
  refine ⟨(chart 0).symm 0,(chart 0).map_target (mem_univ _),?_⟩
  rw [(chart 0).right_inv (mem_univ _)]
  rfl

theorem affineFlat_not_compact : ¬ IsCompact affineFlat := by
  intro h
  have hc : ContinuousOn (Prod.fst ∘ chart 0) affineFlat :=
    ((chart 0).continuousOn.mono (fun _ hp => hp.1)).fst
  have he : (Prod.fst ∘ chart 0) '' affineFlat = univ := by
    refine eq_univ_of_forall fun z => ⟨(chart 0).symm (z,0),
      ⟨(chart 0).map_target (mem_univ _),?_⟩,?_⟩
    · rw [(chart 0).right_inv (mem_univ _)]
      rfl
    · rw [Function.comp_apply,(chart 0).right_inv (mem_univ _)]
  have hu := h.image_of_continuousOn hc
  rw [he,isCompact_univ_iff] at hu
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) hu

end Levi.CP2.Examples

#print axioms Levi.CP2.Examples.affinePatch
#print axioms Levi.CP2.Examples.affineFlat_nonempty
#print axioms Levi.CP2.Examples.affineFlat_not_compact
