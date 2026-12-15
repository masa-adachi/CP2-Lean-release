import Levi.LeafCount
import Levi.CountableSection
import Levi.RealDense

/-!
# Distinct leaves in an exceptional set and its projective sections

Ambient closedness of a regular leaf already implies compactness and
the local single-plaque property. A genuine projective curve intersects
a single leaf of an exceptional set in countably many points, while the
entire section is uncountable. This distinguishes counting points from
counting the leaves that carry them.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {d q : ℕ} {F : Form d}
    {K : Set P} {x p : P} {g : Vec → ℂ}

/-- No additional local embeddedness hypothesis is required. -/
theorem Presents.leaf_not_compact (h : Presents F B) (hx : B.atlas.regular x) :
    ¬ IsCompact (B.atlas.leaf x) :=
  fun hc => h.no_compact_leaf x (B.compactLeaf_of_isCompact hx hc)

theorem Presents.leaf_not_closed (h : Presents F B) (hx : B.atlas.regular x) :
    ¬ IsClosed (B.atlas.leaf x) :=
  fun hc => h.leaf_not_compact hx hc.isCompact

/-- Deleting any countably many leaves leaves a dense subset. -/
theorem Presents.dense_after_leaves (h : Presents F B) (hk : B.atlas.Exceptional K)
    {A : Set P} (hc : A.Countable) :
    closure (K \ ⋃ x ∈ A, B.atlas.leaf x) = K := by
  apply Subset.antisymm (closure_minimal diff_subset hk.compact.isClosed)
  intro p hp
  apply mem_closure_iff.mpr
  intro V ho hv
  obtain ⟨y,⟨hy,hyk⟩,havoid⟩ :=
    B.avoids_countable_leaves hk h.no_compact_leaf A hc ho ⟨p,hv,hp⟩
  refine ⟨y,hy,hyk,fun hmem => ?_⟩
  obtain ⟨x,hx,hl⟩ := mem_iUnion₂.mp hmem
  exact havoid x hx hl

/-- A leaf closure with only countably many leaves off the singular
set must itself meet the singular set. -/
theorem Presents.closure_of_countably_many_leaves (h : Presents F B)
    (hp : B.atlas.regular p) {A : Set P} (hc : A.Countable)
    (hs : closure (B.atlas.leaf p) \ B.atlas.singular ⊆ ⋃ x ∈ A, B.atlas.leaf x) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  by_contra hno
  obtain ⟨S,hS,hk⟩ := B.atlas.exists_exceptional (B.atlas.regular_compact_of_leaf hp hno)
  have he : S \ ⋃ x ∈ A, B.atlas.leaf x = ∅ := by
    apply eq_empty_of_forall_not_mem
    exact fun x hx => hx.2 (hs ⟨hS hx.1,fun hy => hy (hk.regular hx.1)⟩)
  have hd := h.dense_after_leaves hk hc
  rw [he,closure_empty] at hd
  exact hk.nonempty.ne_empty hd.symm

/-- Near an exceptional point, the equation has an isolated zero on
the central plaque, unless the equation is identically zero. -/
theorem Presents.isolated_plaque_section (h : Presents F B) (hk : B.atlas.Exceptional K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hne : ∃ v, g v ≠ 0) (hp : p ∈ K) {i : I} (hi : p ∈ (B.e i).source) :
    ∀ᶠ y in 𝓝 p, B.t i y = B.t i p → y ∈ zeros g → y = p := by
  obtain ⟨v,ha,he⟩ := h.hol i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z,(B.e i p).2)
  have hz : γ 0 = B.e i p := by simp [γ]
  have hγ : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hγ.continuousAt
  have hv : AnalyticAt ℂ (v ∘ γ) 0 := (show AnalyticAt ℂ v (γ 0) by rwa [hz]).comp hγ
  have hf := (Levi.EntirePolynomial.analyticAt g hg hom _).comp (f := v ∘ γ) hv
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm (γ z) ∈ zeros g → z = 0 := by
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hyes | hno
    · obtain ⟨w,hw⟩ := hne
      apply False.elim
      apply hw
      apply h.dense_plaque hk hp hi g hg hom _ w
      filter_upwards [ht.eventually he,hyes] with z hz' hgz
      obtain ⟨hn,hp'⟩ := hz'
      exact ⟨v (γ z),hn,hp',hgz⟩
    · rw [eventually_nhdsWithin_iff] at hno
      filter_upwards [ht.eventually he,hno] with z hz' hgz heq
      obtain ⟨hn,hp'⟩ := hz'
      by_contra hne'
      apply hgz hne'
      exact (mem_zero_scalar hom hn).mp (hp'.symm ▸ heq)
  have hdiff : Tendsto (fun y => (B.e i y).1 - (B.e i p).1) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self] using (((B.e i).continuousAt hi).fst.tendsto.sub_const (B.e i p).1)
  filter_upwards [hdiff.eventually hzero,(B.e i).open_source.mem_nhds hi] with y hy hyi heq hyz
  have hy' : γ ((B.e i y).1 - (B.e i p).1) = B.e i y := by
    change (B.e i y).2 = (B.e i p).2 at heq
    simp [γ,← heq]
  rw [hy',(B.e i).left_inv hyi] at hy
  exact (B.e i).injOn hyi hi (Prod.ext (sub_eq_zero.mp (hy hyz)) heq)

/-- Each individual leaf in the minimal set has countable intersection
with any fixed proper projective curve. -/
theorem Presents.countable_leaf_section (h : Presents F B) (hk : B.atlas.Exceptional K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hne : ∃ v, g v ≠ 0) (x : P) :
    (K ∩ zeros g ∩ B.atlas.leaf x).Countable := by
  obtain ⟨J,hJ,hcov⟩ := B.countable_box_cover
  let D (i : I) (t : ℂ) := (K ∩ zeros g) ∩ (B.atlas.U i ∩ B.t i ⁻¹' {t})
  have hd (i : I) (t : ℂ) : (D i t).Countable := by
    rw [← image_id (D i t)]
    apply Boxes.countable_image_local
    rintro p ⟨⟨hp,_⟩,hi,ht⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h.isolated_plaque_section hk hg hom hne hp hi] with y hy hym
    exact hy ((show B.t i y = t from hym.2.2).trans (show B.t i p = t from ht).symm) hym.1.2
  have hc : (⋃ i ∈ J, ⋃ t ∈ B.atlas.trace (B.atlas.leaf x) i, D i t).Countable :=
    hJ.biUnion fun i _ => (B.countable_leaf_trace x i).biUnion fun t _ => hd i t
  apply hc.mono
  rintro p ⟨hp,hl⟩
  obtain ⟨i,hi,hpi⟩ := hcov p (hk.regular hp.1)
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr
    ⟨B.t i p,⟨p,⟨hpi,hl⟩,rfl⟩,hp,hpi,rfl⟩⟩

/-- A projective section still has uncountably many points after deleting
an arbitrary countable family of leaves. -/
theorem Presents.section_after_leaves (h : Presents F B) (hk : B.atlas.Exceptional K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hne : ∃ v, g v ≠ 0) {A : Set P} (hc : A.Countable) :
    ¬ ((K ∩ zeros g) \ ⋃ x ∈ A, B.atlas.leaf x).Countable := by
  intro hrest
  have hall : (⋃ x ∈ A, (K ∩ zeros g ∩ B.atlas.leaf x)).Countable :=
    hc.biUnion fun x _ => h.countable_leaf_section hk hg hom hne x
  apply h.uncountable_section hk hg hom
  apply (hrest.union hall).mono
  intro y hy
  by_cases hh : y ∈ ⋃ x ∈ A, B.atlas.leaf x
  · obtain ⟨x,hx,hl⟩ := mem_iUnion₂.mp hh
    exact Or.inr (mem_iUnion₂.mpr ⟨x,hx,hy,hl⟩)
  · exact Or.inl ⟨hy,hh⟩

end Levi.CP2
