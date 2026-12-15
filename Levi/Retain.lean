import Levi.Ratio
import Levi.ProjectiveClosure

/-!
# From plaque germs to saturated sets

The horizontal germs in a normalized flow box determine the whole plaque
on a closed subset. Consequently a compact subset retaining holomorphic
discs of a regular compact saturated set is itself saturated.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology
open Levi.FlowBox

/-- Propagate the horizontal germs in one box along the connected plaque. -/
theorem contains_of_plaque_germs {X I : Type*} [TopologicalSpace X]
    {B : Boxes X I} {S : Set X} (hc : IsClosed S)
    (germ : ∀ p ∈ S, ∀ i, p ∈ (B.e i).source →
      ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z, (B.e i p).2) ∈ S)
    {x : X} {i : I} (hx : x ∈ S) (hi : x ∈ (B.e i).source) : B.plaque i x ⊆ S := by
  let D := B.plaque i x
  let U := (closure (D \ S))ᶜ
  have hop : D ∩ S ⊆ U := by
    rintro p ⟨⟨hp,he⟩,hs⟩ hf
    have ht : Tendsto (fun y => (B.e i y).1 - (B.e i p).1) (𝓝 p) (𝓝 0) := by
      simpa only [sub_self] using
        (((B.e i).continuousAt hp).fst.tendsto.sub_const (B.e i p).1)
    obtain ⟨y,⟨⟨hy,hy'⟩,hn⟩,hgy⟩ :=
      ((mem_closure_iff_frequently.mp hf).and_eventually (ht.eventually (germ p hs i hp))).exists
    have eq : (B.e i p).2 = (B.e i y).2 := he.trans hy'.symm
    rw [add_sub_cancel, eq, Prod.mk.eta, (B.e i).left_inv hy] at hgy
    exact hn hgy
  have hsub : D ∩ U ⊆ S := by
    rintro p ⟨hp,hu⟩
    by_contra hn
    exact hu (subset_closure (show p ∈ D \ S from ⟨hp,hn⟩))
  have hcover : D ⊆ U ∪ Sᶜ := by
    intro p hp
    by_cases hs : p ∈ S
    · exact Or.inl (hop ⟨hp,hs⟩)
    · exact Or.inr hs
  have hdis : D ∩ (U ∩ Sᶜ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro p ⟨hp,hu,hn⟩
    exact hn (hsub ⟨hp,hu⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp (B.plaque_connected hi)
      U Sᶜ isClosed_closure.isOpen_compl hc.isOpen_compl hcover hdis with hu | hs
  · exact fun _ hp => hsub ⟨hp,hu hp⟩
  · exact False.elim (hs ⟨hi,rfl⟩ hx)

/-- Local horizontal invariance suffices. No analyticity of S is needed. -/
theorem regular_compact_of_plaque_germs {X I : Type*} [TopologicalSpace X] [T2Space X]
    {B : Boxes X I} {S : Set X} (hne : S.Nonempty) (hc : IsCompact S)
    (reg : ∀ ⦃p⦄, p ∈ S → B.atlas.regular p)
    (germ : ∀ p ∈ S, ∀ i, p ∈ (B.e i).source →
      ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z, (B.e i p).2) ∈ S) :
    B.atlas.RegularCompact S := by
  refine ⟨hne,hc,reg,B.atlas.saturated_of_step ?_⟩
  rintro x y hx ⟨i,hi,hy,he⟩
  exact contains_of_plaque_germs hc.isClosed germ hx hi ⟨hy,he.symm⟩

/-- Retention of disc germs gives the horizontal invariance used above.
In particular this applies to the extremal level of a degree-zero ratio. -/
theorem LiftedBoxes.retain {I : Type*} {B : Boxes P I} {K S : Set P}
    (h : LiftedBoxes B) (hK : B.atlas.RegularCompact K) (sub : S ⊆ K)
    (hne : S.Nonempty) (hc : IsCompact S) (hr : RetainsDiscs K S) :
    B.atlas.RegularCompact S := by
  apply regular_compact_of_plaque_germs hne hc (fun _ hp => hK.regular (sub hp))
  intro p hp i hi
  obtain ⟨v,ha,he⟩ := h i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hm := ht.eventually he
  obtain ⟨hv,hvp⟩ := hm.self_of_nhds
  have h0 : (v ∘ γ) 0 ∈ cone S := by
    refine ⟨hv, ?_⟩
    have h0eq : mk (v (γ 0)) hv = p := hvp.trans (by rw [hz, (B.e i).left_inv hi])
    exact h0eq.symm ▸ hp
  have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
    ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
  have hin : ∀ᶠ z in 𝓝 (0 : ℂ), (v ∘ γ) z ∈ cone K := by
    filter_upwards [hm,him] with z hzm hzt
    obtain ⟨hn,he'⟩ := hzm
    refine ⟨hn, ?_⟩
    simp only [Function.comp_apply,he']
    apply hK.saturated (sub hp)
    refine B.atlas.step_leaf ⟨i,hi,(B.e i).map_target hzt,?_⟩
    change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
    rw [(B.e i).right_inv hzt]
  have hinS := hr (v ∘ γ) h0 (AnalyticAt.comp (f := γ) (by rwa [hz]) hg) hin
  filter_upwards [hinS,hm] with z hzS hzm
  obtain ⟨_,hzmem⟩ := hzS
  obtain ⟨_,he'⟩ := hzm
  change (B.e i).symm (γ z) ∈ S
  rw [← he']
  exact hzmem

end Levi.CP2
