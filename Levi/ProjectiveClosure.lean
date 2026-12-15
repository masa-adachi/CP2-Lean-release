import Levi.ProjectiveFoliation
import Levi.Hyperplane
import Levi.Affine

/-!
# Leaf closures in the presence of an invariant projective line

The proof of the special case does not use an analytic metric on a
complement, intersection theory or the abstract rank-one hypotheses.
It is valid for every compatible presentation, in every degree.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology
open Levi.FlowBox
variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- Ordinary affine holomorphicity of inverse flow boxes gives homogeneous lifts. -/
theorem lifted_of_affine (h : ∀ i p, p ∈ (B.e i).source →
    ∀ j, p ∈ (chart j).source → AnalyticAt ℂ (chart j ∘ (B.e i).symm) (B.e i p)) :
    LiftedBoxes B := by
  intro i p hp
  obtain ⟨j,hj⟩ := chart_cover p
  refine ⟨rep j ∘ (chart j ∘ (B.e i).symm),
    (rep_analytic j _).comp (h i p hp j hj), ?_⟩
  have he : ∀ᶠ z in 𝓝 (B.e i p), (B.e i).symm z ∈ (chart j).source := by
    have hc := (B.e i).continuousAt_symm ((B.e i).map_source hp)
    exact hc.preimage_mem_nhds ((chart j).open_source.mem_nhds (by rwa [(B.e i).left_inv hp]))
  filter_upwards [he] with z hz
  exact ⟨rep_ne j _, (chart j).left_inv hz⟩

/-- In a saturated set, moving the first coordinate supplies a genuine
nonconstant disc at each regular point. -/
theorem LiftedBoxes.discs (h : LiftedBoxes B)
    (reg : ∀ ⦃p⦄, p ∈ K → B.atlas.regular p) (sat : B.atlas.Saturated K) :
    HasDiscs K := by
  intro p hp
  obtain ⟨i, hi⟩ := reg hp
  obtain ⟨v, ha, he⟩ := h i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hm := ht.eventually he
  obtain ⟨hv, hvp⟩ := hm.self_of_nhds
  have heq : mk (v (γ 0)) hv = p := hvp.trans (by rw [hz, (B.e i).left_inv hi])
  have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
    ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
  refine ⟨v ∘ γ, hv, heq, AnalyticAt.comp (f := γ) (by rwa [hz]) hg, ?_, ?_⟩
  · filter_upwards [hm, him] with z hzm hzt
    obtain ⟨hn, he'⟩ := hzm
    refine ⟨hn, ?_⟩
    simp only [Function.comp_apply, he']
    apply sat hp
    refine B.atlas.step_leaf ⟨i, hi, (B.e i).map_target hzt, ?_⟩
    change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
    rw [(B.e i).right_inv hzt]
  · intro hc
    have hz' : ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 := by
      filter_upwards [hc, hm, him] with z hzc hzm hzt
      obtain ⟨hn,he'⟩ := hzm
      have hgp : (B.e i).symm (γ z) = p := he'.symm.trans hzc.choose_spec
      have hf : γ z = B.e i p := ((B.e i).right_inv hzt).symm.trans (congrArg (B.e i) hgp)
      have h₁ : (B.e i p).1 + z = (B.e i p).1 := congrArg Prod.fst hf
      exact add_eq_left.mp h₁
    obtain ⟨z, hne, hz0⟩ := (eventually_mem_nhdsWithin.and
      (hz'.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
    exact hne hz0

theorem Presents.discs (h : Presents F B) (hK : B.atlas.RegularCompact K) :
    HasDiscs K := h.hol.discs hK.regular hK.saturated

/-- The polar at any chosen w has a zero on a hypothetical compact
saturated regular set. Equivalently, its projective tangent lines cover
the plane. This includes foliations without invariant algebraic curves. -/
theorem Presents.polar (h : Presents F B) (hK : B.atlas.RegularCompact K) (w : Vec) :
    ∃ v : Vec, ∃ hv : v ≠ 0, CP2.mk v hv ∈ K ∧ (∑ j, F.A v j * w j) = 0 := by
  apply (h.discs hK).meets hK.nonempty hK.compact (d := d) (fun v => ∑ j, F.A v j * w j)
  · exact Differentiable.sum fun j _ => (F.entire j).mul_const _
  · intro c v
    simp only [F.hom, Finset.mul_sum, mul_assoc]

/-- The invariant-line case, with no input from the complementary PDE. -/
theorem Presents.no_regular_compact (h : Presents F B)
    {L : Vec →L[ℂ] ℂ} (hL : F.Invariant L) : ¬ B.atlas.RegularCompact K := by
  intro hK
  obtain ⟨_, hv, hp, hl⟩ := (h.discs hK).meets_line hK.nonempty hK.compact L
  exact h.avoids_line hK hL hv hp hl

theorem Presents.no_exceptional (h : Presents F B)
    {L : Vec →L[ℂ] ℂ} (hL : F.Invariant L) : ∀ K, ¬ B.atlas.Exceptional K :=
  fun _ hK => h.no_regular_compact hL hK.toRegularCompact

theorem Presents.leaf_closure (h : Presents F B)
    {L : Vec →L[ℂ] ℂ} (hL : F.Invariant L) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (h.no_exceptional hL)

theorem Presents.no_levi_flat (h : Presents F B)
    {L : Vec →L[ℂ] ℂ} (hL : F.Invariant L) : ¬ B.LeviFlat K :=
  fun hK => h.no_regular_compact hL hK.regular_compact

end Levi.CP2
