import Mathlib.Topology.Separation.Regular
import Mathlib.Order.Filter.Finite

/-!
# Gluing germs over a compact set

Agreement of germs on K only gives an open neighborhood after shrinking.
This proof shrinks before passing to the finite subcover.
-/
open Set Filter Topology

namespace Levi

theorem glue_near_compact {X Y : Type*} [TopologicalSpace X] [RegularSpace X]
    [Nonempty Y] {K : Set X} (hc : IsCompact K)
    (f : K → X → Y) (U : K → Set X) (hu : ∀ p : K, U p ∈ 𝓝 p.val)
    (h : ∀ p ∈ K, ∀ i j, p ∈ U i → p ∈ U j → f i =ᶠ[𝓝 p] f j) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ g : X → Y,
      ∀ x ∈ V, ∃ i, x ∈ U i ∧ g =ᶠ[𝓝 x] f i := by
  classical
  choose W hw hs using fun i => (hasBasis_opens_closure i.val).mem_iff.mp (hu i)
  have hcvr : K ⊆ ⋃ i, W i := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(hw _).1⟩
  obtain ⟨s,hsub⟩ := hc.elim_finite_subcover W (fun i => (hw i).2) hcvr
  let C := {x | ∀ i ∈ s, ∀ j ∈ s, x ∈ W i → x ∈ W j → f i x = f j x}
  have hg : K ⊆ interior C := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ x in 𝓝 p, ∀ i ∈ s, ∀ j ∈ s, x ∈ W i → x ∈ W j → f i x = f j x
    refine (eventually_all_finset s).mpr fun i _ => (eventually_all_finset s).mpr fun j _ => ?_
    by_cases hi : p ∈ closure (W i)
    · by_cases hj : p ∈ closure (W j)
      · exact (h p hp i j (hs i hi) (hs j hj)).mono fun _ he _ _ => he
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with x hx _ hj'
        exact False.elim (hx (subset_closure hj'))
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hi] with x hx hi' _
      exact False.elim (hx (subset_closure hi'))
  let O := ⋃ i ∈ s, W i
  have ho : IsOpen O := isOpen_biUnion (fun i _ => (hw i).2)
  have sel (x : X) (hx : x ∈ O) : ∃ i ∈ s, x ∈ W i := by
    obtain ⟨i,h,hw⟩ := mem_iUnion₂.mp hx
    exact ⟨i,h,hw⟩
  let g (x : X) := if hx : x ∈ O then f (sel x hx).choose x else Classical.arbitrary Y
  refine ⟨O ∩ interior C,ho.inter isOpen_interior,subset_inter hsub hg,g,?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi,hi'⟩ := sel x hx
  refine ⟨i,hs i (subset_closure hi'),?_⟩
  filter_upwards [ho.mem_nhds hx,mem_interior_iff_mem_nhds.mp hx',
    (hw i).2.mem_nhds hi'] with y hy hy' hyi
  rw [show g y = f (sel y hy).choose y by simp [g,hy]]
  exact hy' _ (sel y hy).choose_spec.1 i hi (sel y hy).choose_spec.2 hyi

end Levi
