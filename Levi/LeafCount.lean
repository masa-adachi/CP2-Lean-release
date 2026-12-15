import Levi.FlowBox
import Mathlib.Topology.Bases
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Countable transverse traces of individual leaves

An arbitrary atlas can have uncountably many boxes. A countable subcover
of its regular part suffices for plaque chains, since a connected plaque
cannot meet two classes of the restricted relation. We use this fact to
propagate countability of transverse traces.
-/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Levi.FlowBox.Boxes

variable {X I : Type*} [TopologicalSpace X] (B : Boxes X I)

/-- Saturation in a covering family implies saturation in the full atlas. -/
theorem saturated_of_subcover {S : Set X} {J : Set I}
    (cover : ∀ x, B.atlas.regular x → ∃ j ∈ J, x ∈ B.atlas.U j)
    (propagate : ∀ i ∈ J, ∀ x ∈ B.atlas.U i, ∀ y ∈ B.atlas.U i,
      B.t i x = B.t i y → x ∈ S → y ∈ S) :
    B.atlas.Saturated S := by
  apply B.atlas.saturated_of_step
  rintro x y hx ⟨i,hix,hiy,he⟩
  let D := B.plaque i x
  have local_const (z : X) (hz : z ∈ D) :
      ∀ᶠ w in 𝓝 z, w ∈ D → (w ∈ S ↔ z ∈ S) := by
    obtain ⟨j,hj,hjz⟩ := cover z ⟨i,hz.1⟩
    obtain ⟨W,ho,hw,hs,hc⟩ := B.atlas.compatible i j z hz.1 hjz
    filter_upwards [ho.mem_nhds hw] with w hww hd
    have ht : B.t j w = B.t j z := hc w hww (hd.2.trans hz.2.symm)
    exact ⟨propagate j hj w (hs hww).2 z hjz ht, propagate j hj z hjz w (hs hww).2 ht.symm⟩
  let U := (closure (D \ S))ᶜ
  let V := (closure (D ∩ S))ᶜ
  have cover' : D ⊆ U ∪ V := by
    intro z hz
    by_cases hzs : z ∈ S
    · left
      intro h
      obtain ⟨w,⟨hw,hn⟩,hh⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
        (local_const z hz)).exists
      exact hn ((hh hw).mpr hzs)
    · right
      intro h
      obtain ⟨w,⟨hw,hn⟩,hh⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
        (local_const z hz)).exists
      exact hzs ((hh hw).mp hn)
  have dis : D ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro z ⟨hz,hu,hv⟩
    by_cases hzs : z ∈ S
    · exact hv (subset_closure ⟨hz,hzs⟩)
    · exact hu (subset_closure ⟨hz,hzs⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp (B.plaque_connected hix)
      U V isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl cover' dis with hu | hv
  · have hy : y ∈ D := ⟨hiy,he.symm⟩
    exact by_contra fun hn => hu hy (subset_closure ⟨hy,hn⟩)
  · exact False.elim (hv ⟨hix,rfl⟩ (subset_closure ⟨⟨hix,rfl⟩,hx⟩))

variable [SecondCountableTopology X]

theorem countable_box_cover :
    ∃ J : Set I, J.Countable ∧ ∀ x, B.atlas.regular x → ∃ j ∈ J, x ∈ B.atlas.U j := by
  obtain ⟨J,hJ,he⟩ := isOpen_iUnion_countable B.atlas.U B.atlas.open_domain
  refine ⟨J,hJ,fun x hx => ?_⟩
  simpa only [mem_iUnion,exists_prop] using
    (show x ∈ ⋃ j ∈ J, B.atlas.U j from he.symm ▸ mem_iUnion.mpr hx)

variable {B}

theorem countable_image_local {S : Set X} {Y : Type*} {f : X → Y}
    (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, f y = f x) :
    (f '' S).Countable := by
  obtain ⟨T,_,hc,hs⟩ := countable_cover_nhdsWithin (s := S)
    (f := fun x => {y | f y = f x}) h
  apply (hc.image f).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
  exact ⟨y,hyt,Eq.symm hxy⟩

variable (B)

/-- A fixed plaque has countable trace in every other chart. -/
theorem countable_trace_fiber (i j : I) (t : ℂ) :
    (B.atlas.trace (B.atlas.U i ∩ B.t i ⁻¹' {t}) j).Countable := by
  apply countable_image_local
  rintro x ⟨hxj,hxi,hxt⟩
  obtain ⟨W,ho,hw,_,hc⟩ := B.atlas.compatible i j x hxi hxj
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ho.mem_nhds hw] with y hy hym
  exact hc _ hy ((show B.t i y = t from hym.2.2).trans (show B.t i x = t from hxt).symm)

/-- Enlarge by one step in the selected family. -/
private def enlarge (J : Set I) (S : Set X) :=
  {y | ∃ i ∈ J, y ∈ B.atlas.U i ∧ B.t i y ∈ B.atlas.trace S i}

private theorem countable_enlarge {J : Set I} (hc : J.Countable) {S : Set X}
    (hs : ∀ i, (B.atlas.trace S i).Countable) (j : I) :
    (B.atlas.trace (B.enlarge J S) j).Countable := by
  have h : (⋃ i ∈ J, ⋃ t ∈ B.atlas.trace S i,
      B.atlas.trace (B.atlas.U i ∩ B.t i ⁻¹' {t}) j).Countable :=
    hc.biUnion fun i _ => (hs i).biUnion fun t _ => B.countable_trace_fiber i j t
  apply h.mono
  rintro _ ⟨y,⟨hyj,i,hi,hyi,ht⟩,rfl⟩
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨B.t i y,ht,y,⟨hyj,hyi,rfl⟩,rfl⟩⟩

/-- Each leaf meets only countably many plaques of each box. -/
theorem countable_leaf_trace (x : X) (j : I) :
    (B.atlas.trace (B.atlas.leaf x) j).Countable := by
  obtain ⟨J,hJ,hcover⟩ := B.countable_box_cover
  let A (n : ℕ) := (B.enlarge J)^[n] ({x} : Set X)
  have step (n : ℕ) : A (n+1) = B.enlarge J (A n) := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : ∀ i, (B.atlas.trace (A n) i).Countable := by
    induction n with
    | zero =>
      intro i
      apply ((countable_singleton x).image (B.t i)).mono
      exact image_mono inter_subset_right
    | succ n ih =>
      rw [step]
      exact B.countable_enlarge hJ ih
  have hs : B.atlas.Saturated (⋃ n, A n) := by
    apply B.saturated_of_subcover hcover
    intro i hi p hp q hq he h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    apply mem_iUnion.mpr
    refine ⟨n+1,?_⟩
    rw [step]
    exact ⟨i,hi,hq,p,⟨hp,hn⟩,he⟩
  have hx : x ∈ ⋃ n, A n := mem_iUnion.mpr ⟨0,mem_singleton _⟩
  apply (countable_iUnion (fun n => hc n j)).mono
  rintro _ ⟨y,⟨hy,hl⟩,rfl⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hx hl)
  exact mem_iUnion.mpr ⟨n,y,⟨hy,hn⟩,rfl⟩

omit [SecondCountableTopology X] in
/-- A countable relatively open piece of the transverse trace of a closed
saturated set gives an isolated plaque in that very piece. -/
theorem single_of_countable_trace {K : Set X} (hk : IsClosed K) (hs : B.atlas.Saturated K)
    {i : I} {V : Set ℂ} (ho : IsOpen V) (hne : (V ∩ B.atlas.trace K i).Nonempty)
    (hc : (V ∩ B.atlas.trace K i).Countable) :
    ∃ p ∈ K, p ∈ B.atlas.U i ∧ B.t i p ∈ V ∧ B.atlas.Isolated K i p := by
  obtain ⟨t,ht,ht'⟩ := hne
  have hu : t ∈ B.atlas.trace univ i := by
    obtain ⟨p,⟨hi,_⟩,he⟩ := ht'
    exact ⟨p,⟨hi,mem_univ _⟩,he⟩
  have hnu : V ∩ B.atlas.trace univ i ∈ 𝓝 t :=
    (ho.inter (B.atlas.trace_open isOpen_univ i)).mem_nhds ⟨ht,hu⟩
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnu
  let D := Metric.ball t r ∩ B.atlas.trace K i
  let S := closure D
  have hm : S ⊆ V ∩ B.atlas.trace K i := by
    have hsb : S ⊆ Metric.closedBall t r :=
      closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    have hsc : S ⊆ closure (B.atlas.trace K i) := closure_mono inter_subset_right
    intro z hz
    obtain ⟨hzv,hzu⟩ := hball (hsb hz)
    exact ⟨hzv,(B.atlas.trace_relatively_closed hs hk i).subset ⟨hzu,hsc hz⟩⟩
  letI : Nonempty S := ⟨⟨t,subset_closure ⟨Metric.mem_ball_self hr,ht'⟩⟩⟩
  letI : Countable S := (hc.mono hm).to_subtype
  letI : CompleteSpace S := isClosed_closure.completeSpace_coe
  have he : (⋃ x : S, ({x} : Set S)) = univ := by ext; simp
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_singleton) he
  obtain ⟨W,hW,heq⟩ := (isOpen_induced_iff (f := (Subtype.val : S → ℂ))).mp
    (isOpen_interior (s := ({x} : Set S)))
  have hyw : y.val ∈ W := show y ∈ (Subtype.val : S → ℂ) ⁻¹' W from heq.symm ▸ hy
  have uniq (v : ℂ) (hvs : v ∈ S) (hvw : v ∈ W) : v = x.val := by
    have h : (⟨v,hvs⟩ : S) ∈ (Subtype.val : S → ℂ) ⁻¹' W := hvw
    rw [heq] at h
    exact congrArg Subtype.val (show (⟨v,hvs⟩ : S) = x from mem_singleton_iff.mp (interior_subset h))
  obtain ⟨z,hzw,hz⟩ := mem_closure_iff.mp (show y.val ∈ closure D from y.property) W hW hyw
  obtain ⟨p,⟨hi,hp⟩,hpz⟩ := hz.2
  refine ⟨p,hp,hi,?_, W ∩ Metric.ball t r,hW.inter Metric.isOpen_ball,?_,?_⟩
  · change B.atlas.coord i p ∈ V
    rw [hpz]
    exact (hm (subset_closure hz)).1
  · rw [hpz]
    exact ⟨hzw,hz.1⟩
  · intro u huu hut
    rw [hpz]
    exact (uniq u (subset_closure ⟨huu.2,hut⟩) huu.1).trans (uniq z (subset_closure hz) hzw).symm

/-- Ambient compactness alone forces the local single-plaque property. -/
theorem compactLeaf_of_isCompact [T2Space X] {x : X} (hx : B.atlas.regular x)
    (hc : IsCompact (B.atlas.leaf x)) : B.atlas.CompactLeaf x := by
  obtain ⟨i,hi⟩ := hx
  have hs := B.atlas.leaf_saturated x
  obtain ⟨p,hp,hpi,_,his⟩ := B.single_of_countable_trace hc.isClosed hs
    (i := i) isOpen_univ ⟨_,mem_univ _,x,⟨hi,B.atlas.self_leaf ⟨i,hi⟩⟩,rfl⟩
    ((B.countable_leaf_trace x i).mono inter_subset_right)
  exact ⟨⟨i,hi⟩,hc,fun _ hy => B.atlas.single_plaque_propagates hs ⟨i,hpi,his⟩
    (B.atlas.leaf_trans (B.atlas.leaf_symm hp) hy)⟩

omit [SecondCountableTopology X] in
theorem uncountable_trace [T2Space X] {K : Set X} (h : B.atlas.Exceptional K)
    (hn : B.atlas.NoCompactLeaf) {i : I} {V : Set ℂ} (ho : IsOpen V)
    (hne : (V ∩ B.atlas.trace K i).Nonempty) :
    ¬ (V ∩ B.atlas.trace K i).Countable := by
  intro hc
  obtain ⟨p,hp,hpi,_,his⟩ := B.single_of_countable_trace h.compact.isClosed h.saturated ho hne hc
  exact hn p (B.atlas.compactLeaf_of_single_plaque h hp ⟨i,hpi,his⟩)

/-- Even in a relatively open piece of a minimal set, any countable
collection of leaves misses some transverse values. -/
theorem avoids_countable_leaves [T2Space X] {K : Set X} (h : B.atlas.Exceptional K)
    (hn : B.atlas.NoCompactLeaf) (A : Set X) (hc : A.Countable)
    {V : Set X} (ho : IsOpen V) (hne : (V ∩ K).Nonempty) :
    ∃ y ∈ V ∩ K, ∀ x ∈ A, y ∉ B.atlas.leaf x := by
  obtain ⟨p,hpv,hp⟩ := hne
  obtain ⟨i,hi⟩ := h.regular hp
  have hct : (⋃ x ∈ A, B.atlas.trace (B.atlas.leaf x) i).Countable :=
    hc.biUnion fun x _ => B.countable_leaf_trace x i
  have hne' : (B.atlas.trace V i ∩ B.atlas.trace K i).Nonempty :=
    ⟨_,⟨p,⟨hi,hpv⟩,rfl⟩,p,⟨hi,hp⟩,rfl⟩
  by_contra hno
  apply B.uncountable_trace h hn (B.atlas.trace_open ho i) hne'
  apply hct.mono
  rintro _ ⟨⟨y,⟨hyi,hyv⟩,rfl⟩,z,⟨hzi,hzk⟩,he⟩
  have hyk := h.saturated hzk (B.atlas.step_leaf ⟨i,hzi,hyi,he⟩)
  by_contra hmiss
  apply hno
  refine ⟨y,⟨hyv,hyk⟩,fun x hx hl => hmiss ?_⟩
  exact mem_iUnion₂.mpr ⟨x,hx,y,⟨hyi,hl⟩,rfl⟩

end Levi.FlowBox.Boxes
