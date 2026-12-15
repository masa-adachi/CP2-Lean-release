import Levi.LocalTangent
import Levi.LocalCovector

/-!
# Tangent discs from plaques of a directed holomorphic atlas

Each regular point has a local lift of an inverse flow box. Varying
its first coordinate yields a nonconstant disc in any saturated set
through the point. The directing condition applies at every nearby
point of that disc, since the second coordinate stays constant.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {K : Set P} {L : P → P}

def Directs (B : Boxes P I) (L : P → P) : Prop :=
  ∀ p, B.atlas.regular p → LineAt L p ∧ ∀ (i : I), p ∈ (B.e i).source →
    ∀ (z : ℂ) (u : ℂ → Vec), u z ≠ 0 → point (u z) = p → AnalyticAt ℂ u z →
      (∀ᶠ w in 𝓝 z, B.t i (point (u w)) = B.t i p) →
      ∀ v : Vec, v ≠ 0 → point v = L p → ∑ j, v j * deriv u z j = 0

/-- A lifted horizontal coordinate disc through the specified point.
Its first coordinate varies by translation, so the germ is nonconstant. -/
theorem LiftedBoxes.plaqueDisc (hb : LiftedBoxes B) {p : P} {i : I}
    (hi : p ∈ (B.e i).source) :
    ∃ u : ℂ → Vec, u 0 ≠ 0 ∧ point (u 0) = p ∧ AnalyticAt ℂ u 0 ∧
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (u z) = p) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0 ∧ point (u z) ∈ (B.e i).source ∧
        B.t i (point (u z)) = B.t i p := by
  obtain ⟨v, hv, hp⟩ := mk_surjective p
  obtain ⟨f, hf, ha, hs⟩ := hb.sectionThrough i hv (by rwa [point_eq hv, hp])
  rw [point_eq hv, hp] at hf ha hs
  let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hu := ht.eventually hs
  refine ⟨f ∘ γ, ?_, ?_, AnalyticAt.comp (f := γ) (by rwa [hz]) hg, ?_, ?_⟩
  · simpa only [Function.comp_apply, hz, hf] using hv
  · simp only [Function.comp_apply, hz, hf, point_eq hv, hp]
  · intro hc
    obtain ⟨z, hne, he, hw⟩ := (eventually_mem_nhdsWithin.and
      ((hc.and hu).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
    have eq : γ z = B.e i p := hw.2.2.symm.trans (congrArg (B.e i) he)
    exact hne (add_eq_left.mp (show (B.e i p).1 + z = (B.e i p).1 from congrArg Prod.fst eq))
  · exact hu.mono fun _ hw => ⟨hw.1, hw.2.1, (congrArg Prod.snd hw.2.2).trans rfl⟩

theorem Directs.tangentDiscs (hl : Directs B L) (hb : LiftedBoxes B)
    (hK : B.atlas.RegularCompact K) : TangentDiscs K L := by
  intro p hp
  obtain ⟨i, hi⟩ := hK.regular hp
  obtain ⟨u, hn, he, ha, hvar, hs⟩ := hb.plaqueDisc (i := i) hi
  refine ⟨u, hn, he, ha, hvar, ?_⟩
  filter_upwards [hs.eventually_nhds, ha.eventually_analyticAt] with z hz hu
  obtain ⟨hv, hsrc, ht⟩ := hz.self_of_nhds
  exact ⟨hv, hK.saturated hp (B.atlas.step_leaf ⟨i, hi, hsrc, ht.symm⟩),
    (hl _ ⟨i, hsrc⟩).2 i hsrc z u hv rfl hu
      (hz.mono fun _ hw => hw.2.2.trans ht.symm)⟩

end Levi.CP2
