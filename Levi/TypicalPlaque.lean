import Levi.Consequences

/-!
# Homogeneous uniqueness on a single lifted plaque

The exceptional case works at every point. For a smooth Levi-flat the
proof applies off the closed algebraic part, an open nonempty subset in
the relative topology. The center of each lift is recorded projectively.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {K : Set P} {p : P} {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d}

/-- At a point outside the algebraic part any smooth patch supplies the
desired germ. A relation on it would put its center in the smooth core. -/
theorem SmoothLeviFlat.typical_plaque_at (h : SmoothLeviFlat K)
    (hp : p ∈ K \ algebraicPart K) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ point (v 0) = p ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) ∧
      (∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
        (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0) := by
  obtain ⟨S⟩ := h.patches p hp.1
  obtain ⟨v,ha,he⟩ := S.lift_slice
  obtain ⟨hv,hvp⟩ := he.self_of_nhds
  refine ⟨v,ha,hv,(point_eq hv).trans (hvp.trans S.base),?_,?_⟩
  · filter_upwards [he,S.in_set] with z hz hk
    obtain ⟨hn,eq⟩ := hz
    exact ⟨hn,by rwa [eq]⟩
  · intro q f hf hom hz w
    exact by_contra fun hw => hp.2 ⟨q,f,hf,hom,⟨w,hw⟩,S.core_of_slice hom he hz⟩

/-- Existence without a prescribed center for smooth Levi-flat hypersurfaces. -/
theorem SmoothLeviFlat.typical_plaque (h : SmoothLeviFlat K) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) ∧
      (∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
        (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0) := by
  obtain ⟨_,hp⟩ := h.nonalgebraic_open.2
  obtain ⟨v,ha,hv,_,hin,hd⟩ := h.typical_plaque_at hp
  exact ⟨v,ha,hv,hin,hd⟩

/-- The fixed transverse coordinate of a box lifts a nonalgebraic germ
through any specified point of an exceptional minimal set. -/
theorem Presents.typical_plaque_at (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hp : p ∈ K) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ point (v 0) = p ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) ∧
      (∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
        (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0) := by
  obtain ⟨i,hi⟩ := hK.regular hp
  obtain ⟨u,ha,he⟩ := h.hol i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hm := ht.eventually he
  obtain ⟨hv,hvp⟩ := hm.self_of_nhds
  have heq : CP2.mk (u (γ 0)) hv = p := hvp.trans (by rw [hz, (B.e i).left_inv hi])
  have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
    ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
  refine ⟨u ∘ γ,AnalyticAt.comp (f := γ) (by rwa [hz]) hg,hv,(point_eq hv).trans heq,?_,?_⟩
  · filter_upwards [hm,him] with z hzm hzt
    obtain ⟨hn,he'⟩ := hzm
    refine ⟨hn,?_⟩
    simp only [Function.comp_apply,he']
    apply hK.saturated hp
    refine B.atlas.step_leaf ⟨i,hi,(B.e i).map_target hzt,?_⟩
    change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
    rw [(B.e i).right_inv hzt]
  · intro q f hf hom hzero
    apply h.dense_plaque hK hp hi f hf hom
    filter_upwards [hm,hzero] with z hzm hzf
    obtain ⟨hn,he'⟩ := hzm
    exact ⟨_,hn,he',hzf⟩

/-- Existence without a prescribed center for exceptional minimal sets. -/
theorem Presents.typical_plaque (h : Presents F B) (hK : B.atlas.Exceptional K) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) ∧
      (∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
        (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0) := by
  obtain ⟨_,hp⟩ := hK.nonempty
  obtain ⟨v,ha,hv,_,hin,hd⟩ := h.typical_plaque_at hK hp
  exact ⟨v,ha,hv,hin,hd⟩

end Levi.CP2
