import Mathlib.Topology.Covering
import Mathlib.Topology.Connected.Basic

/-!
# A covering criterion by local sections

When a continuous locally injective map admits sections through every
point over a common connected open neighborhood in the base, the sections
give all the sheets of a trivialization. We use surjectivity to supply an
index for the total function underlying a partial homeomorphism.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- In the bundled encoding a trivialization maps all of E to the product
of the base and the fiber, even outside its specified source. -/
theorem covering_surjective_of_nonempty [Nonempty E] (h : IsCoveringMap p) :
    Function.Surjective p := by
  intro x
  let e := (h x).toTrivialization
  let z := Classical.choice (inferInstance : Nonempty E)
  exact ⟨(e z).2.val,(e z).2.property⟩

private theorem sections_eq [T2Space E] {s t : X → E} {U : Set X}
    (hi : ∀ z, ∃ W ∈ 𝓝 z, InjOn p W) (hc : IsPreconnected U)
    (hs : ContinuousOn s U) (ht : ContinuousOn t U)
    (hps : ∀ x ∈ U, p (s x) = x) (hpt : ∀ x ∈ U, p (t x) = x)
    {x : X} (hx : x ∈ U) (he : s x = t x) : EqOn s t U := by
  have step (a : X) (ha : a ∈ U) : ∀ᶠ b in 𝓝[U] a, s a = t a ↔ s b = t b := by
    by_cases heq : s a = t a
    · obtain ⟨W,hW,hpw⟩ := hi (s a)
      have hW' : W ∈ 𝓝 (t a) := heq ▸ hW
      filter_upwards [eventually_mem_nhdsWithin,(hs a ha).preimage_mem_nhdsWithin hW,
        (ht a ha).preimage_mem_nhdsWithin hW'] with b hb hs' ht'
      exact iff_of_true heq (hpw hs' ht' ((hps b hb).trans (hpt b hb).symm))
    · obtain ⟨V,W,hV,hW,hsv,htw,hdis⟩ := t2_separation heq
      filter_upwards [(hs a ha).preimage_mem_nhdsWithin (hV.mem_nhds hsv),
        (ht a ha).preimage_mem_nhdsWithin (hW.mem_nhds htw)] with b hb hb'
      exact iff_of_false heq (fun h => Set.disjoint_left.mp hdis (show s b ∈ V from hb) (h.symm ▸ (show t b ∈ W from hb')))
  intro y hy
  exact (hc.induction₂ (fun a b => s a = t a ↔ s b = t b)
    step (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy).mp he

theorem evenlyCovered_of_sections [T2Space E] (hp : Continuous p)
    (hi : ∀ z, ∃ W ∈ 𝓝 z, InjOn p W)
    {x : X} (hx : ∃ e, p e = x) {U : Set X} (ho : IsOpen U) (hu : x ∈ U)
    (hc : IsPreconnected U)
    (H : ∀ z, p z ∈ U → ∃ s : X → E, ContinuousOn s U ∧
      (∀ y ∈ U, p (s y) = y) ∧ s (p z) = z) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  classical
  obtain ⟨e,he⟩ := hx
  have H' (z : E) : ∃ s : X → E, p z ∈ U →
      ContinuousOn s U ∧ (∀ y ∈ U, p (s y) = y) ∧ s (p z) = z := by
    by_cases hz : p z ∈ U
    · obtain ⟨s,h⟩ := H z hz
      exact ⟨s,fun _ => h⟩
    · exact ⟨fun _ => e,fun h => False.elim (hz h)⟩
  choose s hs using H'
  let I := {z : E // p z = x}
  letI : TopologicalSpace I := ⊥
  haveI : DiscreteTopology I := discreteTopology_bot I
  let j (z : E) : I :=
    if hz : p z ∈ U then ⟨s z x,(hs z hz).2.1 _ hu⟩ else ⟨e,he⟩
  have hj (z : E) (hz : p z ∈ U) : (j z).val = s z x := by simp [j,hz]
  have hiU (i : I) : p i.val ∈ U := by rw [i.property]; exact hu
  have hiS (i : I) : s i.val x = i.val := by
    simpa only [i.property] using (hs i.val (hiU i)).2.2
  have huniq {z w : E} (hz : p z ∈ U) (hw : p w ∈ U) {y : X} (hy : y ∈ U)
      (hey : s z y = s w y) : EqOn (s z) (s w) U :=
    sections_eq hi hc (hs z hz).1 (hs w hw).1 (hs z hz).2.1 (hs w hw).2.1 hy hey
  have hjc (z : E) (hz : p z ∈ U) : ContinuousAt j z := by
    obtain ⟨W,hW,hpw⟩ := hi z
    have h₁ : ContinuousAt (s z ∘ p) z :=
      ((hs z hz).1.continuousAt (ho.mem_nhds hz)).comp hp.continuousAt
    have hw : W ∈ 𝓝 ((s z ∘ p) z) := by rw [Function.comp_apply,(hs z hz).2.2]; exact hW
    apply (continuousAt_const (y := j z)).congr
    filter_upwards [hp.continuousAt.preimage_mem_nhds (ho.mem_nhds hz),hW,
      h₁.preimage_mem_nhds hw] with w hu' hw' hsw
    have hsw' : s z (p w) = w := hpw hsw hw' ((hs z hz).2.1 _ hu')
    apply Subtype.ext
    rw [hj z hz,hj w hu']
    exact huniq hz hu' hu' (hsw'.trans (hs w hu').2.2.symm) hu
  have hsC (i : I) : ContinuousOn (s i.val) U := (hs i.val (hiU i)).1
  have hinv : ContinuousOn (fun v : X × I => s v.2.val v.1) (U ×ˢ univ) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have hct : ContinuousAt (fun w : X × I => s v.2.val w.1) v :=
      ((hsC v.2).continuousAt (ho.mem_nhds hv.1)).comp continuousAt_fst
    apply hct.congr
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_discrete ({v.2} : Set I)).mem_nhds (mem_singleton v.2))] with w hw
    rw [show w.2 = v.2 from hw]
  let e' : Trivialization I p := {
    toFun := fun z => (p z,j z)
    invFun := fun v => s v.2.val v.1
    source := p ⁻¹' U
    target := U ×ˢ univ
    map_source' := fun _ h => ⟨h,mem_univ _⟩
    map_target' := fun v hv => by
      change p (s v.2.val v.1) ∈ U
      rw [(hs v.2.val (hiU v.2)).2.1 _ hv.1]
      exact hv.1
    left_inv' := fun z hz =>
      (huniq (hiU (j z)) hz hu ((hiS (j z)).trans (hj z hz)) hz).trans (hs z hz).2.2
    right_inv' := fun v hv => by
      have h₁ := (hs v.2.val (hiU v.2)).2.1 _ hv.1
      apply Prod.ext h₁
      let w := s v.2.val v.1
      have hw : p w ∈ U := h₁.symm ▸ hv.1
      have hs' : s w v.1 = s v.2.val v.1 := by
        have ht := (hs w hw).2.2
        rw [show p w = v.1 from h₁] at ht
        exact ht
      apply Subtype.ext
      exact (hj w hw).trans ((huniq hw (hiU v.2) hv.1 hs' hu).trans (hiS v.2))
    open_source := ho.preimage hp
    open_target := ho.prod isOpen_univ
    continuousOn_toFun := fun z hz => (hp.continuousAt.prodMk (hjc z hz)).continuousWithinAt
    continuousOn_invFun := hinv
    baseSet := U
    open_baseSet := ho
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }
  exact (show IsEvenlyCovered p x I from ⟨inferInstance,e',hu⟩).to_isEvenlyCovered_preimage

end Levi.Transverse
