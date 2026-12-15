import Mathlib.Logic.Relation
import Mathlib.Order.Zorn
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# The topological reduction in Part V, pp. 1–2

A flow box is used only through its open domain and its continuous open
transverse coordinate. The transverse coordinate on an overlapping box
is locally constant along each plaque. This is weaker than a holomorphic
atlas. Singularities are precisely points outside all flow boxes.

Leaves and saturation are *derived* from finite chains of plaques.
For a compact Hausdorff preconnected ambient space we prove the
leaf-closure conclusion assuming nonempty singular locus, absence of
compact embedded leaves, and the analytic obstruction to a witness.
No analytic estimate or intersection-theoretic fact is built into an atlas.
-/

open Set

namespace Levi.Minimal

variable {X I T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- Transverse-coordinate data. Values of the coordinate outside its box are ignored. -/
structure Atlas (X I T : Type*) [TopologicalSpace X] [TopologicalSpace T] where
  U : I → Set X
  coord : I → X → T
  open_domain : ∀ i, IsOpen (U i)
  preimage_open : ∀ i V, IsOpen V → IsOpen (U i ∩ coord i ⁻¹' V)
  image_open : ∀ i V, IsOpen V → IsOpen (coord i '' (U i ∩ V))
  compatible : ∀ i j x, x ∈ U i → x ∈ U j →
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U i ∩ U j ∧
      ∀ y ∈ W, coord i y = coord i x → coord j y = coord j x

namespace Atlas

variable (F : Atlas X I T) {x y z : X} {K H : Set X}

def regular (x : X) : Prop := ∃ i, x ∈ F.U i

def singular : Set X := {x | ¬ F.regular x}

/-- Two points are on a common plaque. -/
def step (x y : X) : Prop :=
  ∃ i, x ∈ F.U i ∧ y ∈ F.U i ∧ F.coord i x = F.coord i y

/-- Positive-length transitive closure, so singular points have empty leaf. -/
def leaf (x : X) : Set X := {y | Relation.TransGen F.step x y}

def Saturated (K : Set X) : Prop := ∀ ⦃x y⦄, x ∈ K → y ∈ F.leaf x → y ∈ K

structure RegularCompact (K : Set X) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  regular : ∀ ⦃x⦄, x ∈ K → F.regular x
  saturated : F.Saturated K

/-- Minimality among nonempty compact saturated sets in the regular locus. -/
structure Exceptional (K : Set X) : Prop extends F.RegularCompact K where
  minimal : ∀ ⦃H⦄, F.RegularCompact H → H ⊆ K → K ⊆ H

theorem singular_closed : IsClosed F.singular := by
  have h : F.singular = (⋃ i, F.U i)ᶜ := by
    ext p
    simp [singular, regular]
  rw [h]
  exact (isOpen_iUnion F.open_domain).isClosed_compl

theorem step_symm (h : F.step x y) : F.step y x := by
  obtain ⟨i, hx, hy, e⟩ := h
  exact ⟨i, hy, hx, e.symm⟩

theorem step_leaf (h : F.step x y) : y ∈ F.leaf x := Relation.TransGen.single h

theorem self_leaf (h : F.regular x) : x ∈ F.leaf x := by
  obtain ⟨i, hi⟩ := h
  exact F.step_leaf ⟨i, hi, hi, rfl⟩

theorem leaf_symm (h : y ∈ F.leaf x) : x ∈ F.leaf y := by
  change Relation.TransGen F.step x y at h
  exact h.swap.mono (fun _ _ he => F.step_symm he)

theorem leaf_trans (h : y ∈ F.leaf x) (g : z ∈ F.leaf y) : z ∈ F.leaf x :=
  Relation.TransGen.trans h g

theorem regular_of_leaf (h : y ∈ F.leaf x) : F.regular y := by
  obtain ⟨_, _, i, _, hy, _⟩ := Relation.TransGen.tail'_iff.mp h
  exact ⟨i, hy⟩

theorem leaf_eq (h : y ∈ F.leaf x) : F.leaf y = F.leaf x :=
  Subset.antisymm (fun _ hy => F.leaf_trans h hy)
    (fun _ hx => F.leaf_trans (F.leaf_symm h) hx)

theorem leaf_saturated (x : X) : F.Saturated (F.leaf x) :=
  fun _ _ h g => F.leaf_trans h g

theorem saturated_of_step (h : ∀ ⦃x y⦄, x ∈ K → F.step x y → y ∈ K) :
    F.Saturated K := by
  intro p q hp hpq
  change Relation.TransGen F.step p q at hpq
  induction hpq with
  | single a => exact h hp a
  | tail _ a ih => exact h ih a

theorem saturated_compl (h : F.Saturated K) : F.Saturated Kᶜ :=
  fun _ _ hx hyx hy => hx (h hy (F.leaf_symm hyx))

/-- In a flow box a saturated set has product form in transverse coordinates. -/
theorem product_form (h : F.Saturated K) (i : I) :
    F.U i ∩ K = F.U i ∩ F.coord i ⁻¹' (F.coord i '' (F.U i ∩ K)) := by
  ext p
  constructor
  · exact fun hp => ⟨hp.1, p, hp, rfl⟩
  · rintro ⟨hp, q, ⟨hq,hqK⟩, e⟩
    exact ⟨hp, h hqK (F.step_leaf ⟨i, hq, hp, e⟩)⟩

/-- Openness of the projections transports interior points across any plaque. -/
theorem saturated_interior (h : F.Saturated K) : F.Saturated (interior K) := by
  apply F.saturated_of_step
  rintro p q hp ⟨i, hpU, hqU, e⟩
  let V := F.coord i '' (F.U i ∩ interior K)
  refine mem_interior.mpr ⟨F.U i ∩ F.coord i ⁻¹' V, ?_,
    F.preimage_open i V (F.image_open i _ isOpen_interior), hqU, p, ⟨hpU,hp⟩, e⟩
  rintro z ⟨hz, w, ⟨hw,hwK⟩, ew⟩
  exact h (interior_subset hwK) (F.step_leaf ⟨i, hw, hz, ew⟩)

theorem saturated_closure (h : F.Saturated K) : F.Saturated (closure K) := by
  rw [closure_eq_compl_interior_compl]
  exact F.saturated_compl (F.saturated_interior (F.saturated_compl h))

theorem saturated_frontier (h : F.Saturated K) : F.Saturated (frontier K) := by
  rw [frontier_eq_closure_inter_closure]
  exact fun _ _ hx hy => ⟨F.saturated_closure h hx.1 hy,
    F.saturated_closure (F.saturated_compl h) hx.2 hy⟩

section Compact

variable [T2Space X]

/-- Cantor intersection plus Zorn, with no global compactness requirement. -/
theorem exists_exceptional (h : F.RegularCompact K) :
    ∃ H, H ⊆ K ∧ F.Exceptional H := by
  let S := {H : Set X | F.RegularCompact H}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hlin hn
    have hc' : ∀ s ∈ c, F.RegularCompact s := fun _ hs => hc hs
    haveI : Nonempty c := hn.to_subtype
    have hd : DirectedOn (· ⊇ ·) c := by
      intro a ha b hb
      rcases hlin.total ha hb with hab | hba
      · exact ⟨a, ha, Subset.rfl, hab⟩
      · exact ⟨b, hb, hba, Subset.rfl⟩
    have hn' : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd
        (fun _ hs => (hc' _ hs).nonempty) (fun _ hs => (hc' _ hs).compact)
        (fun _ hs => (hc' _ hs).compact.isClosed)
    obtain ⟨a, ha⟩ := hn
    have hs : ⋂₀ c ⊆ a := sInter_subset_of_mem ha
    have hcl : IsClosed (⋂₀ c) :=
      isClosed_sInter (fun _ hb => (hc' _ hb).compact.isClosed)
    refine ⟨⋂₀ c, ⟨hn', (hc' a ha).compact.of_isClosed_subset hcl hs,
      fun _ hx => (hc' a ha).regular (hs hx), ?_⟩, fun _ hb => sInter_subset_of_mem hb⟩
    exact fun _ _ hx hy => mem_sInter.mpr fun b hb =>
      (hc' b hb).saturated (mem_sInter.mp hx b hb) hy
  obtain ⟨H, hH, hm⟩ := zorn_superset_nonempty S hchain K h
  exact ⟨H, hH, hm.1, fun _ hA hsub => hm.2 hA hsub⟩

/-- Every leaf in the minimal set is dense in the set. -/
theorem closure_leaf_eq (h : F.Exceptional K) (hx : x ∈ K) :
    closure (F.leaf x) = K := by
  have hs : closure (F.leaf x) ⊆ K :=
    closure_minimal (fun _ hy => h.saturated hx hy) h.compact.isClosed
  refine Subset.antisymm hs (h.minimal ?_ hs)
  exact ⟨⟨x, subset_closure (F.self_leaf (h.regular hx))⟩,
    h.compact.of_isClosed_subset isClosed_closure hs, fun _ hy => h.regular (hs hy),
    F.saturated_closure (F.leaf_saturated x)⟩

/-- Minimality forces the entire minimal set to be its frontier. -/
theorem frontier_eq [PreconnectedSpace X] (hSing : F.singular.Nonempty)
    (h : F.Exceptional K) : frontier K = K := by
  have hn : K ≠ univ := by
    obtain ⟨x,hx⟩ := hSing
    exact fun he => hx (h.regular (he.symm ▸ mem_univ x))
  have hs : frontier K ⊆ K := h.compact.isClosed.frontier_subset
  refine Subset.antisymm hs (h.minimal ?_ hs)
  exact ⟨nonempty_frontier_iff.mpr ⟨h.nonempty, hn⟩,
    h.compact.of_isClosed_subset isClosed_frontier hs, fun _ hx => h.regular (hs hx),
    F.saturated_frontier h.saturated⟩

theorem interior_empty [PreconnectedSpace X] (hSing : F.singular.Nonempty)
    (h : F.Exceptional K) : interior K = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro x hx
  have hfront : x ∈ frontier K := (F.frontier_eq hSing h).symm ▸ interior_subset hx
  exact hfront.2 hx

end Compact

/-- The trace of a saturated set in a flow box's transverse coordinate. -/
def trace (K : Set X) (i : I) : Set T := F.coord i '' (F.U i ∩ K)

theorem trace_open (h : IsOpen K) (i : I) : IsOpen (F.trace K i) :=
  F.image_open i K h

theorem trace_compl (h : F.Saturated K) (i : I) :
    F.trace Kᶜ i = F.trace univ i \ F.trace K i := by
  ext t
  constructor
  · rintro ⟨p, ⟨hp, hpK⟩, rfl⟩
    refine ⟨⟨p, ⟨hp, mem_univ p⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hq, hqK⟩, he⟩
    exact hpK (h hqK (F.step_leaf ⟨i, hq, hp, he⟩))
  · rintro ⟨⟨p, ⟨hp, _⟩, rfl⟩, hno⟩
    exact ⟨p, ⟨hp, fun hpK => hno ⟨p, ⟨hp, hpK⟩, rfl⟩⟩, rfl⟩

/-- Closedness is relative to the transverse coordinate image, not its boundary. -/
theorem trace_relatively_closed (h : F.Saturated K) (hcl : IsClosed K) (i : I) :
    F.trace univ i ∩ closure (F.trace K i) = F.trace K i := by
  ext t
  constructor
  · rintro ⟨ht, hc⟩
    by_contra hno
    have hopen := F.trace_open hcl.isOpen_compl i
    rw [F.trace_compl h i] at hopen
    obtain ⟨u, ⟨_, hu⟩, hu'⟩ := mem_closure_iff.mp hc _ hopen ⟨ht,hno⟩
    exact hu hu'
  · rintro ht
    refine ⟨?_, subset_closure ht⟩
    obtain ⟨p, ⟨hp,_⟩, e⟩ := ht
    exact ⟨p, ⟨hp, mem_univ p⟩, e⟩

theorem trace_empty_interior (h : F.Saturated K) (hem : interior K = ∅) (i : I) :
    interior (F.trace K i) = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro t ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := interior_subset ht
  have hpin : p ∈ interior K := by
    refine mem_interior.mpr ⟨F.U i ∩ F.coord i ⁻¹' (interior (F.trace K i)), ?_,
      F.preimage_open i _ isOpen_interior, hp, ht⟩
    rintro q ⟨hq,hqt⟩
    obtain ⟨z, ⟨hz,hzK⟩, e⟩ := interior_subset hqt
    exact h hzK (F.step_leaf ⟨i,hz,hq,e⟩)
  exact (eq_empty_iff_forall_not_mem.mp hem p) hpin

/-- A closed saturated set with empty interior has nowhere dense transverse trace. -/
theorem trace_nowhere_dense (h : F.Saturated K) (hcl : IsClosed K)
    (hem : interior K = ∅) (i : I) : interior (closure (F.trace K i)) = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro t ht
  obtain ⟨u, hu, htrace⟩ := mem_closure_iff.mp (interior_subset ht) _ isOpen_interior ht
  have hD : u ∈ F.trace univ i := by
    obtain ⟨x, ⟨hx,_⟩, e⟩ := htrace
    exact ⟨x, ⟨hx,mem_univ x⟩, e⟩
  have huint : u ∈ interior (F.trace K i) := by
    refine mem_interior.mpr
      ⟨F.trace univ i ∩ interior (closure (F.trace K i)), ?_,
        (F.trace_open isOpen_univ i).inter isOpen_interior, hD, hu⟩
    exact (inter_subset_inter_right _ interior_subset).trans_eq
      (F.trace_relatively_closed h hcl i)
  exact (eq_empty_iff_forall_not_mem.mp (F.trace_empty_interior h hem i) u) huint

/-- An isolated transverse value, expressed using an open set containing it. -/
def Isolated (K : Set X) (i : I) (x : X) : Prop :=
  ∃ V : Set T, IsOpen V ∧ F.coord i x ∈ V ∧
    ∀ t ∈ V, t ∈ F.trace K i → t = F.coord i x

def SinglePlaque (K : Set X) (x : X) : Prop :=
  ∃ i, x ∈ F.U i ∧ F.Isolated K i x

/-- The ambient subset of a leaf is compact and locally just one plaque. -/
def CompactLeaf (x : X) : Prop :=
  F.regular x ∧ IsCompact (F.leaf x) ∧
    ∀ y ∈ F.leaf x, F.SinglePlaque (F.leaf x) y

def NoCompactLeaf : Prop := ∀ x, ¬ F.CompactLeaf x

/-- The three topological hypotheses on the compact set in Part V (1). -/
structure Witness (K : Set X) : Prop extends F.RegularCompact K where
  empty_interior : interior K = ∅
  accumulation : ∃ x ∈ K, ∃ i, x ∈ F.U i ∧
    F.coord i x ∈ closure (F.trace K i \ {F.coord i x})

theorem accumulation_of_not_isolated {i : I} (h : ¬ F.Isolated K i x) :
    F.coord i x ∈ closure (F.trace K i \ {F.coord i x}) := by
  apply mem_closure_iff.mpr
  intro V hV hx
  by_contra hno
  exact h ⟨V, hV, hx, fun t ht ht' =>
    by_contradiction fun he => hno ⟨t, ht, ht', he⟩⟩

/-- Isolatedness in one box implies isolatedness in every overlapping box
at that point. The projection being open and the two plaques matching locally
are essential here. -/
theorem isolated_change (h : F.Saturated K) {i j : I}
    (hi : x ∈ F.U i) (hj : x ∈ F.U j) (his : F.Isolated K i x) :
    F.Isolated K j x := by
  obtain ⟨V, ho, hv, hu⟩ := his
  obtain ⟨W, how, hw, _, hc⟩ := F.compatible i j x hi hj
  let A := W ∩ (F.U i ∩ F.coord i ⁻¹' V)
  have hA : IsOpen A := how.inter (F.preimage_open i V ho)
  refine ⟨F.coord j '' (F.U j ∩ A), F.image_open j _ hA,
    ⟨x, ⟨hj, hw, hi, hv⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, ⟨hyj, hyw, hyi, hyv⟩, rfl⟩ ⟨z, ⟨hzj,hzk⟩, e⟩
  have hyk := h hzk (F.step_leaf ⟨j, hzj, hyj, e⟩)
  exact hc y hyw (hu _ hyv ⟨y, ⟨hyi, hyk⟩, rfl⟩)

theorem single_plaque_propagates (h : F.Saturated K)
    (h₀ : F.SinglePlaque K x) (hy : y ∈ F.leaf x) : F.SinglePlaque K y := by
  let S := {p | F.SinglePlaque K p}
  have hS : F.Saturated S := by
    apply F.saturated_of_step
    rintro p q ⟨i, hp, hi⟩ ⟨j, hpj, hqj, e⟩
    refine ⟨j, hqj, ?_⟩
    unfold Isolated
    rw [← e]
    exact F.isolated_change h hp hpj hi
  exact hS h₀ hy

section ExceptionalSets

variable [T2Space X]

/-- If one transverse point is isolated then the minimal set is a single leaf.
Use density of every leaf to enter the isolated plaque. -/
theorem leaf_eq_of_single_plaque (h : F.Exceptional K) (hx : x ∈ K)
    (hs : F.SinglePlaque K x) : F.leaf x = K := by
  obtain ⟨i, hi, V, ho, hv, hu⟩ := hs
  refine Subset.antisymm (fun _ hy => h.saturated hx hy) ?_
  intro y hy
  have hd : x ∈ closure (F.leaf y) := by rw [F.closure_leaf_eq h hy]; exact hx
  obtain ⟨z, ⟨hz, hzv⟩, hzy⟩ := mem_closure_iff.mp hd _ (F.preimage_open i V ho) ⟨hi,hv⟩
  have e := hu _ hzv ⟨z, ⟨hz, h.saturated hy hzy⟩, rfl⟩
  exact F.leaf_symm (F.leaf_trans hzy (F.step_leaf ⟨i, hz, hi, e⟩))

theorem compactLeaf_of_single_plaque (h : F.Exceptional K) (hx : x ∈ K)
    (hs : F.SinglePlaque K x) : F.CompactLeaf x := by
  have he := F.leaf_eq_of_single_plaque h hx hs
  refine ⟨h.regular hx, he.symm ▸ h.compact, ?_⟩
  intro y hy
  rw [he]
  exact F.single_plaque_propagates h.saturated hs hy

/-- The stronger conclusion that *every* transverse point is non-isolated. -/
theorem perfect_trace (hNC : F.NoCompactLeaf) (h : F.Exceptional K)
    (hx : x ∈ K) {i : I} (hi : x ∈ F.U i) :
    F.coord i x ∈ closure (F.trace K i \ {F.coord i x}) :=
  F.accumulation_of_not_isolated fun hs =>
    hNC x (F.compactLeaf_of_single_plaque h hx ⟨i, hi, hs⟩)

theorem exceptional_witness [PreconnectedSpace X]
    (hSing : F.singular.Nonempty) (hNC : F.NoCompactLeaf)
    (hK : F.Exceptional K) : F.Witness K := by
  obtain ⟨p, hp⟩ := hK.nonempty
  obtain ⟨i, hi⟩ := hK.regular hp
  exact ⟨hK.toRegularCompact, F.interior_empty hSing hK,
    p, hp, i, hi, F.perfect_trace hNC hK hp hi⟩

omit [T2Space X] in
theorem regular_compact_of_leaf [CompactSpace X] (hx : F.regular x)
    (h : ¬ (closure (F.leaf x) ∩ F.singular).Nonempty) :
    F.RegularCompact (closure (F.leaf x)) :=
  ⟨⟨x, subset_closure (F.self_leaf hx)⟩, isClosed_closure.isCompact,
    fun y hy => by_contradiction fun hs => h ⟨y, hy, hs⟩,
    F.saturated_closure (F.leaf_saturated x)⟩

theorem no_exceptional_iff [CompactSpace X] :
    (∀ K, ¬ F.Exceptional K) ↔
    ∀ x, F.regular x → (closure (F.leaf x) ∩ F.singular).Nonempty := by
  constructor
  · intro h x hx
    by_contra hno
    obtain ⟨K, _, hK⟩ := F.exists_exceptional (F.regular_compact_of_leaf hx hno)
    exact h K hK
  · intro h K hK
    obtain ⟨x, hx⟩ := hK.nonempty
    obtain ⟨y, hy, hs⟩ := h x (hK.regular hx)
    rw [F.closure_leaf_eq hK hx] at hy
    exact hs (hK.regular hy)

theorem closure_meets_singular [CompactSpace X] [PreconnectedSpace X]
    (hSing : F.singular.Nonempty) (hNC : F.NoCompactLeaf)
    (hObs : ∀ K, ¬ F.Witness K) (hx : F.regular x) :
    (closure (F.leaf x) ∩ F.singular).Nonempty :=
  F.no_exceptional_iff.mp
    (fun K hK => hObs K (F.exceptional_witness hSing hNC hK)) x hx

end ExceptionalSets

end Atlas
end Levi.Minimal
