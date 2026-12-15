import Levi.StraightDefs

/-!
# Assembling the straightening charts

On an overlap, both transverse differentials are nonzero multiples of
the same homogeneous form. Pulling them back along a lifted plaque of
the first box gives zero for the second differential as well. Constancy
on a small disk in each plaque gives the transverse change of variable.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Metric Levi.FlowBox

variable {d : ℕ} {F : Form d}

namespace StraightBox

theorem on_curve (a : StraightBox F) {v : Vec} (hv : v ≠ 0) (hx : point v ∈ a.e.source) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (γ : ℂ → Vec) (t : ℂ) w, γ t = v → HasDerivAt γ w t →
      HasDerivAt (fun z => (a.e (point (γ z))).2) (c * ∑ j, F.A v j * w j) t := by
  obtain ⟨c,hc,he⟩ := (a.transverse v hv hx).2
  refine ⟨c,hc,?_⟩
  intro γ t w ht hd
  rw [← he w]
  have h := (a.forward v hv hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hd ht.symm
  exact hasFDerivAt_snd.comp_hasDerivAt t h

theorem overlap (a b : StraightBox F) {z : PlanePair} (hz : z ∈ a.e.target)
    (hb : a.e.symm z ∈ b.e.source) :
    AnalyticAt ℂ (b.e ∘ a.e.symm) z ∧
      HasDerivAt (fun t : ℂ => (b.e (a.e.symm (t,z.2))).2) 0 z.1 := by
  obtain ⟨s,hs,he⟩ := a.backward z hz
  obtain ⟨hv,hp⟩ := he.self_of_nhds
  have ha' : point (s z) ∈ a.e.source := hp ▸ a.e.map_target hz
  have hb' : point (s z) ∈ b.e.source := hp ▸ hb
  constructor
  · apply ((b.forward _ hv hb').comp hs).congr
    filter_upwards [he] with y hy
    simp only [Function.comp_apply,hy.2]
  let γ : ℂ → Vec := fun t => s (t,z.2)
  let w := fderiv ℂ s z (1,0)
  have hg : HasDerivAt γ w z.1 :=
    hs.differentiableAt.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2))
  have hline : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨c,hc,hd⟩ := a.on_curve hv ha'
  have hcst : HasDerivAt (fun _ : ℂ => z.2) (c * ∑ j, F.A (s z) j * w j) z.1 := by
    apply (hd γ _ _ rfl hg).congr_of_eventuallyEq
    filter_upwards [hline.eventually he,hline.eventually (a.e.open_target.eventually_mem hz)]
      with t ht ht'
    simp only [γ,ht.2,a.e.right_inv ht']
  have hzero := (mul_eq_zero.mp (hcst.unique (hasDerivAt_const _ _))).resolve_left hc
  obtain ⟨k,_,hk⟩ := b.on_curve hv hb'
  have hder := hk γ _ _ rfl hg
  rw [hzero,mul_zero] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [hline.eventually he] with t ht
  simp only [γ,ht.2]

theorem transverse_change (a b : StraightBox F) {x : P} (ha : x ∈ a.e.source)
    (hb : x ∈ b.e.source) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (a.e x).2 ∧ ∀ᶠ y in 𝓝 x, (b.e y).2 = φ (a.e y).2 := by
  let z := a.e x
  have hz : z ∈ a.e.target := a.e.map_source ha
  have hb' : a.e.symm z ∈ b.e.source := by rwa [show a.e.symm z = x from a.e.left_inv ha]
  let φ := fun t : ℂ => (b.e (a.e.symm (z.1,t))).2
  have ht : AnalyticAt ℂ (fun t : ℂ => (z.1,t)) z.2 := analyticAt_const.prod analyticAt_id
  refine ⟨φ,analyticAt_snd.comp (((a.overlap b hz hb').1).comp (f := fun t : ℂ => (z.1,t)) ht),?_⟩
  have hg : ∀ᶠ u in 𝓝 z, u ∈ a.e.target ∧ a.e.symm u ∈ b.e.source :=
    (a.e.open_target.eventually_mem hz).and
      ((a.e.continuousAt_symm hz).eventually (b.e.open_source.eventually_mem hb'))
  obtain ⟨r,hr,hU⟩ := Metric.eventually_nhds_iff.mp hg
  have he : Tendsto a.e (𝓝 x) (𝓝 z) := a.e.continuousAt ha
  filter_upwards [he.eventually (ball_mem_nhds z hr),a.e.open_source.eventually_mem ha]
    with y hy hy'
  rw [Prod.dist_eq,max_lt_iff] at hy
  let f := fun t : ℂ => (b.e (a.e.symm (t,(a.e y).2))).2
  have hd (t : ℂ) (ht : t ∈ ball z.1 r) : HasDerivAt f 0 t := by
    have hu := hU (y := (t,(a.e y).2)) (by rw [Prod.dist_eq]; exact max_lt ht hy.2)
    exact (a.overlap b hu.1 hu.2).2
  have hh : DifferentiableOn ℂ f (ball z.1 r) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hconst : f (a.e y).1 = f z.1 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball _ _).isPreconnected hh (fun t ht => (hd t ht).deriv) hy.1 (mem_ball_self hr)
  simpa only [f,Prod.mk.eta,a.e.left_inv hy'] using hconst

def atlas (F : Form d) : Boxes P (StraightBox F) where
  e a := a.e
  target a := a.target
  hol a b x ha hb := (a.overlap b (a.e.map_source ha) (by rwa [a.e.left_inv ha])).1
  firstIntegral a b _ := a.transverse_change b

end StraightBox

theorem straightening_of_boxes (F : Form d)
    (h : ∀ p, regPoint F p → ∃ a : StraightBox F, p ∈ a.e.source) :
    ∃ (I : Type) (B : Boxes P I), Presents F B := by
  refine ⟨StraightBox F,StraightBox.atlas F,?_⟩
  constructor
  · intro a p hp
    obtain ⟨s,hs,he⟩ := a.backward _ (a.e.map_source hp)
    refine ⟨s,hs,?_⟩
    filter_upwards [he] with y hy
    exact ⟨hy.1,(point_eq hy.1).symm.trans hy.2⟩
  · intro v hv
    constructor
    · rintro ⟨a,ha⟩
      exact (a.transverse v hv (by rwa [point_eq hv])).1
    · intro hn
      exact h _ ⟨v,hv,rfl,hn⟩
  · intro a _ hv hx
    exact a.on_curve hv hx

end Levi.CP2.Bundle
