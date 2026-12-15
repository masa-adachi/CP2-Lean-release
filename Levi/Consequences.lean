import Levi.Targets

/-!
# Leafwise consequences of the two density arguments
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial

/-- A projective polynomial that holds on a regular leaf holds on the
whole closure. A local section of projectivization avoids any global
choice of representatives. -/
theorem cone_closure {K : Set P} : cone (closure K) ⊆ closure (cone K) := by
  rintro v ⟨hv,hp⟩
  obtain ⟨i,hi⟩ := nonzero_coord hv
  let p := mk v hv
  let f := fun q => v i • lift i q
  have hdiag : p.val i i ≠ 0 := proj_diag_ne.mpr hi
  have he : f p = v := by
    funext j
    change (v i • lift i (mk v hv)) j = _
    rw [Pi.smul_apply,smul_eq_mul,lift_mk,mul_div_cancel₀ _ hi]
  have hf : ContinuousAt f p := continuousAt_const.smul (continuousAt_lift hdiag)
  apply mem_closure_iff.mpr
  intro U ho hm
  have hm' : f ⁻¹' U ∩ (chart i).source ∈ 𝓝 p :=
    inter_mem (hf.preimage_mem_nhds (ho.mem_nhds (by rwa [he]))) ((chart i).open_source.mem_nhds hdiag)
  obtain ⟨q,⟨hq,hs⟩,hk⟩ := mem_closure_iff_nhds.mp hp _ hm'
  have hc : lift i q ∈ cone K := by
    refine ⟨nonzero_of_coord (ne_of_eq_of_ne (lift_self (i := i) (p := q) hs) one_ne_zero),?_⟩
    rwa [mk_lift (i := i) (p := q) hs]
  exact ⟨f q,hq,cone_smul hc hi⟩

/-- A real algebraic relation on just one leaf forces a singularity in
its closure. The equation need not define an invariant curve. -/
theorem Presents.leaf_real_dichotomy {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d}
    (h : Presents F B) {p : P} (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty ∨ RealDense (B.atlas.leaf p) := by
  refine or_iff_not_imp_left.mpr (fun miss => ?_)
  have hk := B.atlas.regular_compact_of_leaf hp miss
  intro q G hom hr hz
  let f := fun v : Vec => eval (Sum.elim v (star v)) G
  have hc : Continuous f := by
    have ha : Continuous (fun v : Vec => Sum.elim v (star v)) := by
      apply continuous_pi
      intro i
      cases i with
      | inl j => exact continuous_apply j
      | inr j => exact (continuous_apply j).comp continuous_star
    exact (continuous_iff_continuousAt.mpr (fun w =>
      (Levi.EntirePolynomial.eval_analyticAt G w).continuousAt)).comp ha
  have hs : closure (cone (B.atlas.leaf p)) ⊆ {v | f v = 0} :=
    closure_minimal hz (isClosed_eq hc continuous_const)
  exact h.real_polynomial_zero hk G hom hr (fun v hv => hs (cone_closure hv))

/-- The union of all plaque germs with an algebraic relation. -/
def algebraicPart (K : Set P) : Set P :=
  {p | ∃ (n : ℕ) (f : Vec → ℂ), Differentiable ℂ f ∧
    (∀ (c : ℂ) v, f (c • v) = c ^ (n+1) * f v) ∧ (∃ w, f w ≠ 0) ∧ p ∈ SmoothCore K f}

/-- If there is an algebraic plaque, one equation accounts for every
algebraic plaque in the hypersurface. -/
theorem SmoothLeviFlat.algebraic_part_eq {K : Set P} (h : SmoothLeviFlat K)
    (hne : (algebraicPart K).Nonempty) :
    ∃ (n : ℕ) (f : Vec → ℂ), Differentiable ℂ f ∧
      (∀ (c : ℂ) v, f (c • v) = c ^ (n+1) * f v) ∧ (∃ w, f w ≠ 0) ∧
      algebraicPart K = SmoothCore K f := by
  obtain ⟨p,n,f,hf,hom,hfn,hp⟩ := hne
  refine ⟨n,f,hf,hom,hfn,Subset.antisymm ?_ (fun _ hx => ⟨n,f,hf,hom,hfn,hx⟩)⟩
  rintro x ⟨_,g,hg,hG,hn,hx⟩
  exact h.core_inclusion hg hG hn hf hom ⟨_,hp⟩ hx

/-- Some nonempty relatively open part of any hypothetical smooth
Levi-flat consists entirely of nonalgebraic plaque germs. -/
theorem SmoothLeviFlat.nonalgebraic_open {K : Set P} (h : SmoothLeviFlat K) :
    IsClosed (algebraicPart K) ∧ (K \ algebraicPart K).Nonempty := by
  by_cases he : (algebraicPart K).Nonempty
  · obtain ⟨n,f,hf,hom,⟨v,hv⟩,heq⟩ := h.algebraic_part_eq he
    rw [heq]
    refine ⟨h.core_closed hf hom,?_⟩
    by_contra hno
    apply hv
    apply h.dense_cone n f hf hom _ v
    rintro w ⟨hw,hp⟩
    exact SmoothCore.zero w ⟨hw, by_contra fun hh => hno ⟨_,hp,hh⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp he, diff_empty]
    exact ⟨isClosed_empty,h.nonempty⟩

end Levi.CP2
