import Levi.PencilSurvivorSigns
import Levi.PencilSides

/-!
# Two sides of a smooth hypersurface in the projective plane

The two possible local side labels form a covering of the ambient
projective plane. A continuous section chooses consistent labels.
This is independent of the foliation and uses only the topological
flattening charts and closedness of the hypersurface.
-/

noncomputable section
namespace Levi.CP2.SideLabel
open Filter Topology Set
open scoped Classical

variable {K : Set P} {x : P} {f g : P → Bool} {i j : Bool}

private def change (K : Set P) (f g : P → Bool) (x : P) (i : Bool) : Bool :=
  if h : ∃ j, ∀ᶠ y in 𝓝 x, y ∉ K → toggle i (f y) = toggle j (g y)
  then h.choose else false

private theorem specification (hs : SmoothLeviFlat K) (hf : x ∈ domain K f)
    (hg : x ∈ domain K g) (i : Bool) :
    ∀ᶠ y in 𝓝 x, y ∉ K → toggle i (f y) = toggle (change K f g x i) (g y) := by
  have he := transition hs hf hg i
  rw [change,dif_pos he]
  exact he.choose_spec

private theorem unique (hs : SmoothLeviFlat K) (hf : x ∈ domain K f) (hg : x ∈ domain K g)
    (he : ∀ᶠ y in 𝓝 x, y ∉ K → toggle i (f y) = toggle j (g y)) :
    change K f g x i = j := by
  have hh := (specification hs hf hg i).and he
  have h : ∃ y, y ∉ K ∧ (y ∉ K → toggle i (f y) = toggle (change K f g x i) (g y)) ∧
      (y ∉ K → toggle i (f y) = toggle j (g y)) := by
    by_cases hx : x ∈ K
    · have hcl := (show ∀ᶠ y in 𝓝 x, Good K f y from hf).self_of_nhds.2 hx true
      obtain ⟨y,hy,hc⟩ := mem_closure_iff_nhds.mp hcl _ hh
      exact ⟨y,hc.1,hy⟩
    · exact ⟨x,hx,hh.self_of_nhds⟩
  obtain ⟨y,hy,ha,hb⟩ := h
  exact cancel _ _ _ ((ha hy).symm.trans (hb hy))

private def bundle (hs : SmoothLeviFlat K) : FiberBundleCore (P → Bool) P Bool where
  baseSet := domain K
  isOpen_baseSet := opened K
  indexAt x := (local_exists hs x).choose
  mem_baseSet_at x := (local_exists hs x).choose_spec
  coordChange := change K
  coordChange_self _ _ hf _ := unique hs hf hf (Eventually.of_forall fun _ _ => rfl)
  continuousOn_coordChange := by
    rintro f g ⟨x,i⟩ ⟨⟨hf,hg⟩,_⟩
    have he : ∀ᶠ y in 𝓝 x, change K f g y i = change K f g x i := by
      filter_upwards [(opened K f).eventually_mem hf,(opened K g).eventually_mem hg,
        (specification hs hf hg i).eventually_nhds] with y hf' hg' hh
      exact unique hs hf' hg' hh
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := change K f g x i)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually he,
      continuousAt_snd.eventually (show ∀ᶠ b in 𝓝 i, b = i by simp [nhds_discrete])] with y h h'
    rwa [h']
  coordChange_comp := by
    rintro f g k x ⟨⟨hf,hg⟩,hk⟩ i
    symm
    apply unique hs hf hk
    filter_upwards [specification hs hf hg i,specification hs hg hk
      (change K f g x i)] with y ha hb hn
    exact (ha hn).trans (hb hn)

private theorem good_of_local (hs : SmoothLeviFlat K) (hg : x ∈ domain K g) (b : Bool)
    (he : ∀ᶠ y in 𝓝 x, y ∉ K → f y = toggle b (g y)) : Good K f x := by
  have h := (show ∀ᶠ y in 𝓝 x, Good K g y from hg).self_of_nhds
  constructor
  · intro hx
    apply ((continuous_of_discreteTopology (f := toggle b)).continuousAt.comp
      (h.1 hx)).congr_of_eventuallyEq
    filter_upwards [hs.compact.isClosed.isOpen_compl.mem_nhds hx,he] with y hn hy
    exact hy hn
  · intro hx i
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨y,⟨hy,he'⟩,hn,hg'⟩ := mem_closure_iff_nhds.mp
      (h.2 hx (toggle b i)) _ (inter_mem hu he)
    refine ⟨y,hy,hn,?_⟩
    rw [he' hn,hg']
    exact (show ∀ b i, toggle b (toggle b i) = i by decide) _ _

/-- A global label compatible with the two local sides. -/
theorem global_exists (hs : SmoothLeviFlat K) : ∃ f, ∀ x, Good K f x := by
  let Z := bundle hs
  have hp : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  have hu : Function.Surjective Z.proj := fun x => ⟨⟨x,false⟩,rfl⟩
  obtain ⟨s,hc,hπ⟩ := covering_section hp hu
  let f (x : P) := toggle (s x).2 (Z.indexAt x x)
  refine ⟨f,?_⟩
  intro x
  let g := Z.indexAt x
  let e := Z.localTriv g
  have hx : x ∈ domain K g := Z.mem_baseSet_at x
  have he : s x ∈ e.source := by
    change Z.proj (s x) ∈ domain K g
    rwa [hπ]
  have hcont : ContinuousAt (fun y => (e (s y)).2) x :=
    ((e.toPartialHomeomorph.continuousAt he).comp hc.continuousAt).snd
  let b := (e (s x)).2
  have hb : ∀ᶠ y in 𝓝 x, (e (s y)).2 = b :=
    hcont.eventually (show ∀ᶠ a in 𝓝 b, a = b by simp [nhds_discrete])
  apply good_of_local hs hx b
  filter_upwards [(opened K g).eventually_mem hx,hb] with y hy hy' hn
  have h : change K (Z.indexAt y) g y (s y).2 = b := by
    change change K (Z.indexAt (Z.proj (s y))) g (Z.proj (s y)) (s y).2 = b at hy'
    simpa only [hπ] using hy'
  rw [← h]
  exact (specification hs (show y ∈ domain K (Z.indexAt y) from Z.mem_baseSet_at y)
    hy (s y).2).self_of_nhds hn

end Levi.CP2.SideLabel


namespace Levi.CP2
open Levi.ConePencil Filter Set Topology

/-- A smooth Levi-flat hypersurface admits two disjoint open sides, each
incident to all of the hypersurface. No connectedness of either side is
required by the pencil construction. -/
theorem SmoothLeviFlat.pencilSides {K : Set P} (hs : SmoothLeviFlat K) :
    Nonempty (PencilSides K) := by
  obtain ⟨f,hf⟩ := SideLabel.global_exists hs
  let S (i : Bool) := {x | x ∉ K ∧ f x = i}
  have ho (i) : IsOpen (S i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,he⟩
    have hi : ∀ᶠ y in 𝓝 x, f y = i :=
      ((hf x).1 hx).eventually (show ∀ᶠ b in 𝓝 (f x), b = i by simp [nhds_discrete,he])
    exact inter_mem (hs.compact.isClosed.isOpen_compl.mem_nhds hx) hi
  have hd {i j : Bool} (hne : i ≠ j) : Disjoint (S i) (S j) :=
    disjoint_left.mpr fun _ hi hj => hne (hi.2.symm.trans hj.2)
  refine ⟨⟨S,ho,hd Bool.false_ne_true,?_,?_⟩⟩
  · ext x
    constructor
    · exact fun h => h.elim (fun h => h.1) (fun h => h.1)
    · intro hx
      cases he : f x
      · exact Or.inl ⟨hx,he⟩
      · exact Or.inr ⟨hx,he⟩
  · intro i
    rw [(ho i).frontier_eq]
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      by_contra h
      have he : f x ≠ i := fun he => hn ⟨h,he⟩
      have hm : x ∈ S (f x) := ⟨h,rfl⟩
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ ((ho _).mem_nhds hm)
      exact disjoint_left.mp (hd he) hy hy'
    · intro hx
      exact ⟨(hf x).2 hx i,fun h => h.1 hx⟩

end Levi.CP2
