import Levi.PencilTwoRegions
import Levi.PencilDistance

/-!
# Choosing two compact interfaces

Extend an arclength height by zero and scale it so that a prescribed
point is in the interior of the core. The entire transition region
lies in the open set where holomorphic transport is defined.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff Classical

variable {D W : Set ℂ}

structure HeightRegions.Adapted (Y : HeightRegions D) (W : Set ℂ) : Prop where
  near : ∀ w ∈ D, Y.y w ≤ 3 → w ∈ W
  order : ∀ p ∈ frontier D, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ w in 𝓝[D] p, Y.y w ≤ C * infDist w Dᶜ

private theorem extend_height (ho : IsOpen D) {y : ℂ → ℝ}
    (hc : ContinuousOn y D) (ht : ∀ p ∈ frontier D, Tendsto y (𝓝[D] p) (𝓝 0)) :
    Continuous (D.indicator y) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : p ∈ D
  · exact (hc.continuousAt (ho.mem_nhds h)).congr
      ((ho.eventually_mem h).mono fun _ hw => (indicator_of_mem hw _).symm)
  change Tendsto _ _ _
  rw [indicator_of_not_mem h]
  have hl : Tendsto y (𝓝[D] p) (𝓝 0) := by
    by_cases hm : p ∈ closure D
    · exact ht p ⟨hm,fun hw => h (interior_subset hw)⟩
    · rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hm
      rw [hm]
      exact tendsto_bot
  rw [← nhdsWithin_univ p,← union_compl_self D, nhdsWithin_union]
  exact tendsto_sup.mpr ⟨hl.congr' (eventually_mem_nhdsWithin.mono fun _ hw =>
    (indicator_of_mem hw _).symm), tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun _ hw => (indicator_of_not_mem hw _).symm)⟩

theorem StraightBoundary.regions (h : StraightBoundary D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hw : IsOpen W) (he : frontier D ⊆ W)
    {x : ℂ} (hx : x ∈ D) :
    ∃ Y : HeightRegions D, Y.Adapted W ∧ 1 < Y.y x := by
  obtain ⟨g,y,⟨A⟩,ha⟩ := h.collar_of_arclength (P := fun _ => 1) ho hb
    (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero) (h.arclength ho)
  obtain ⟨G,C,hc⟩ := A.extend ho (fun _ _ => analyticAt_const)
  let K := insert x (C.K ∪ (closure D \ W))
  have hk : IsCompact K := (C.compact.union (hb.isCompact_closure.diff hw)).insert x
  have hi : K ⊆ D := by
    rintro w (rfl|hm|⟨hm,hn⟩)
    · exact hx
    · exact C.inside hm
    · exact by_contra fun hg => hn (he ⟨hm, fun he => hg (interior_subset he)⟩)
  obtain ⟨m,hm,hmin⟩ := hk.exists_isMinOn ⟨x,mem_insert _ _⟩ (C.cont.mono hi)
  let b := 4 / C.y m
  have hm' := C.positive m (hi hm)
  have hp : 0 < b := by unfold b; positivity
  let f := fun w => b * D.indicator C.y w
  have hlarge (w) (h : w ∈ K) : 3 < f w := by
    simp only [f,indicator_of_mem (hi h)]
    calc
      3 < b * C.y m := by rw [show b = _ from rfl,div_mul_cancel₀ _ hm'.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin h) hp.le
  have hl (w) (h : f w ≤ 3) : w ∉ K := fun hk => (hlarge _ hk).not_le h
  have hn (w) (h : f w ≤ 3) : w ∉ C.K := fun h' => hl _ h (mem_insert_of_mem _ (.inl h'))
  have hf (w) (h : w ∈ D) : f =ᶠ[𝓝 w] fun v => b * C.y v :=
    (ho.eventually_mem h).mono fun _ hv => by simp [f,hv]
  have hy (w) : w ∈ D ↔ 0 < f w := by
    by_cases h : w ∈ D
    · rw [(hf w h).self_of_nhds]
      exact iff_of_true h (mul_pos hp (C.positive _ h))
    · simp [f,h]
  let Y : HeightRegions D := {
    y := f
    cont := continuous_const.mul (extend_height ho C.cont C.trace)
    positive := hy
    bounded := hb
    smooth := fun w hw h => (contDiffAt_const.mul (C.regular w hw (hn w h.le))).congr_of_eventuallyEq
      (hf w hw)
    harmonic := fun w hw h => by
      rw [planarLap_congr (hf w hw),Levi.CP2.ConeMetric.lap_const_mul b
        (C.regular w hw (hn w h.le)),C.harmonic w hw (hn w h.le),mul_zero] }
  refine ⟨Y,⟨fun w h h' => by_contra fun hn => hl w h'
    (mem_insert_of_mem _ (.inr ⟨subset_closure h,hn⟩)),?_⟩,by
      exact lt_trans (by norm_num : (1:ℝ) < 3) (hlarge _ (mem_insert x _))⟩
  intro p hpp
  obtain ⟨s,hs,hd,he⟩ := h p hpp
  obtain ⟨t,ht⟩ := h.arclength ho p hpp
  have hlim := (h.height_ratio ho hpp hs hd he ht).mul
    (FiberSolution.distance_ratio ho hpp hs hd he)
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd),(ht.edge.self_of_nhds hpp).2] at hlim
  refine ⟨b*2,by positivity,?_⟩
  have hz := (hc p hpp).2.trans (ha p hpp t ht).1
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    self_mem_nhdsWithin, hz.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with w h' hw hy' he'
  have hp' : p ∈ Dᶜ := (ho.frontier_eq ▸ hpp : p ∈ closure D \ D).2
  have hi' : 0 < infDist w Dᶜ := (ho.isClosed_compl.not_mem_iff_infDist_pos
    ⟨p,hp'⟩).mp (not_not.mpr hw)
  have hne : height (s w) ≠ 0 := (abs_pos.mpr (show (s w).im ≠ 0 from fun eq =>
    (ho.frontier_eq ▸ he'.mpr eq : w ∈ closure D \ D).2 hw)).ne'
  change height (t w) / height (s w) * (height (s w) / infDist w Dᶜ) < 2 at h'
  rw [div_mul_div_cancel₀ hne] at h'
  change f w ≤ _
  rw [(hf w hw).self_of_nhds]
  change b * C.y w ≤ _
  rw [hy',mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt ((div_lt_iff₀ hi').mp h')) hp.le

end Levi.ConePencil
