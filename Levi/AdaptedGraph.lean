import Levi.PlaqueProjection

/-!
# Local preparation in §7.1 in the projective plane

Starting from the smooth foliated charts in the definition, choose an
affine direction, reparametrize, and apply a holomorphic shear to
straighten the central plaque. The resulting graphs cover the surface
as germs and the vertical derivative never vanishes on a smaller box.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets

namespace Param
variable {g : X → ℂ} {a : ℝ}

def down (g : X → ℂ) (z : D₂) : D₂ := (z.1,z.2 - g (z.1,0))
def up (g : X → ℂ) (z : D₂) : D₂ := (z.1,z.2 + g (z.1,0))

theorem down_diff (hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a))
    {z : D₂} (hz : z.1 ∈ ball (0:ℂ) a) : DifferentiableAt ℂ (down g) z :=
  differentiableAt_fst.prodMk (differentiableAt_snd.sub
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).comp _ differentiableAt_fst))

theorem up_diff (hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a))
    {z : D₂} (hz : z.1 ∈ ball (0:ℂ) a) : DifferentiableAt ℂ (up g) z :=
  differentiableAt_fst.prodMk (differentiableAt_snd.add
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).comp _ differentiableAt_fst))

def shear (hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a)) : PartialHomeomorph D₂ D₂ where
  toFun := down g
  invFun := up g
  source := ball (0 : ℂ) a ×ˢ univ
  target := ball (0 : ℂ) a ×ˢ univ
  map_source' _ h := ⟨h.1,mem_univ _⟩
  map_target' _ h := ⟨h.1,mem_univ _⟩
  left_inv' z _ := by simp [up,down]
  right_inv' z _ := by simp [up,down]
  open_source := isOpen_ball.prod isOpen_univ
  open_target := isOpen_ball.prod isOpen_univ
  continuousOn_toFun z hz := (down_diff hg hz.1).continuousAt.continuousWithinAt
  continuousOn_invFun z hz := (up_diff hg hz.1).continuousAt.continuousWithinAt

def adjusted (i : Fin 3) (p : P) (T : D₂ ≃L[ℂ] D₂)
    (hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a)) : PartialHomeomorph P D₂ :=
  ((chart i).trans (centered T (chart i p)).toPartialHomeomorph).trans (shear hg)

variable {i : Fin 3} {p : P} {T : D₂ ≃L[ℂ] D₂}
    {hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a)}

theorem adjusted_forward (x : P) (hx : x ∈ (adjusted i p T hg).source)
    (j : Fin 3) (hj : x ∈ (chart j).source) :
    DifferentiableAt ℂ (adjusted i p T hg ∘ (chart j).symm) (chart j x) := by
  have hc := ((centered_hol T (chart i p)) _).comp _
    (chart_transition j i x hj hx.1.1).differentiableAt
  have hz : ((centered T (chart i p) ∘ chart i ∘ (chart j).symm) (chart j x)).1 ∈
      ball (0:ℂ) a := by
    rw [Function.comp_apply,Function.comp_apply,(chart j).left_inv hj]
    exact hx.2.1
  exact (down_diff hg hz).comp _ hc

theorem adjusted_inverse (z : D₂) (hz : z ∈ (adjusted i p T hg).target)
    (j : Fin 3) (hj : (adjusted i p T hg).symm z ∈ (chart j).source) :
    DifferentiableAt ℂ (chart j ∘ (adjusted i p T hg).symm) z := by
  let b := (centered T (chart i p)).symm ∘ up g
  have hc : DifferentiableAt ℂ b z :=
    (centered_inv T (chart i p) _).comp _ (up_diff hg hz.1.1)
  have hi : (chart i).symm (b z) ∈ (chart i).source := (chart i).map_target (mem_univ _)
  have hh := (chart_transition i j _ hi hj).differentiableAt
  rw [(chart i).right_inv (show b z ∈ (chart i).target from mem_univ _)] at hh
  exact hh.comp z hc

end Param
open Param

/-- Every sufficiently small graph box contains the germ in the
hypersurface, in addition to the inclusion built into GraphView. -/
def GraphView.Covers {K : Set P} {p : P} (A : GraphView K p) : Prop :=
  ∀ r > 0, ∀ᶠ x in 𝓝 p, x ∈ K →
    ∃ z ∈ ball (0:ℂ) r, ∃ t ∈ ball (0:ℝ) r, A.e x = (z,A.f (z,t))

variable {K : Set P} {p : P}

namespace SmoothPatch
variable (S : SmoothPatch K p) (i : Fin 3) (T : D₂ ≃L[ℂ] D₂)
    (G : PlaqueGraph (fun q => (S.position i T q).1)
      (fun q => (S.position i T q).2) (S.parameter i T))

theorem adjusted_source (hi : p ∈ (chart i).source) :
    p ∈ (adjusted i p T G.hol).source := by
  refine ⟨⟨hi,mem_univ _⟩,?_,mem_univ _⟩
  change (T (chart i p) - T (chart i p)).1 ∈ ball (0:ℂ) G.a
  rw [sub_self]
  exact mem_ball_self G.graph.ha

theorem adjusted_center : adjusted i p T G.hol p = 0 := by
  change down G.g (T (chart i p) - T (chart i p)) = 0
  rw [sub_self]
  exact Prod.ext rfl (show (0:ℂ) - G.g 0 = 0 by simp [G.zero])

theorem adjusted_inside (hi : p ∈ (chart i).source) :
    ∀ᶠ q : X in 𝓝 0, (adjusted i p T G.hol).symm (q.1,straight G.g q) ∈ K := by
  let e := adjusted i p T G.hol
  obtain ⟨r,ht,hr⟩ := G.forward
  have hc : Tendsto (S.e ∘ embed) (𝓝 0) (𝓝 p) := by
    have hu : Tendsto embed (𝓝 0) (𝓝 0) := embed_smooth.continuous.continuousAt.tendsto
    simpa only [S.center] using (S.e.continuousAt S.src).tendsto.comp hu
  have hm : ∀ᶠ q : X in 𝓝 0, S.e (embed (r q)) ∈ e.source :=
    (hc.comp ht).eventually (e.open_source.mem_nhds (S.adjusted_source i T G hi))
  filter_upwards [hr,hm,ht.eventually (S.chart_domain i hi)] with q hq hs hx
  have hp : S.position i T (r q) = (q.1,G.g q) := Prod.ext hq.1 hq.2.2
  have he : e (S.e (embed (r q))) = (q.1,straight G.g q) := congrArg (down G.g) hp
  rw [← he,e.left_inv hs]
  exact (S.flat _ hx.1).mpr rfl

def graphView (hi : p ∈ (chart i).source) : GraphView K p where
  e := adjusted i p T G.hol
  src := S.adjusted_source i T G hi
  center := S.adjusted_center i T G
  forward := adjusted_forward
  inv := adjusted_inverse
  a := G.a
  b := G.b
  f := straight G.g
  graph := G.graph
  inside := S.adjusted_inside i T G hi

theorem graphView_covers (hi : p ∈ (chart i).source) :
    (S.graphView i T G hi).Covers := by
  intro r hr
  have hp : p ∈ S.e.target := by simpa only [S.center] using (S.e.map_source S.src)
  have he : S.e.symm p = 0 := by simpa only [S.center] using S.e.left_inv S.src
  let b (x : P) : X := ((S.e.symm x).1,(S.e.symm x).2.1)
  have ht : Tendsto b (𝓝 p) (𝓝 0) := by
    have h := (S.e.continuousAt_symm hp)
    simpa only [he,Prod.fst_zero,Prod.snd_zero,Prod.mk_zero_zero] using
      (h.fst.prodMk h.snd.fst).tendsto
  have hz : Tendsto (fun x => (adjusted i p T G.hol x).1) (𝓝 p) (𝓝 0) := by
    simpa only [S.adjusted_center i T G,Prod.fst_zero] using
      ((adjusted i p T G.hol).continuousAt (S.adjusted_source i T G hi)).fst.tendsto
  filter_upwards [S.e.open_target.mem_nhds hp,ht.eventually G.backward,
    ht.eventually (continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds (0:ℝ) hr)),
    hz.eventually (ball_mem_nhds (0:ℂ) hr)] with x hx hq h₁ h₂ hK
  have hx' : (S.e.symm x).2.2 = 0 :=
    (S.flat _ (S.e.map_target hx)).mp (by rwa [S.e.right_inv hx])
  have hb : embed (b x) = S.e.symm x := Prod.ext rfl (Prod.ext rfl hx'.symm)
  have hs : S.e (embed (b x)) = x := hb ▸ S.e.right_inv hx
  let z := (S.position i T (b x)).1
  have hz' : (adjusted i p T G.hol x).1 = z := by
    change (centered T (chart i p) (chart i x)).1 =
      (centered T (chart i p) (chart i (S.e (embed (b x))))).1
    rw [hs]
  refine ⟨z,hz' ▸ h₂,(b x).2,h₁,?_⟩
  have hxy : S.position i T (b x) = (z,G.g (z,(b x).2)) := Prod.ext rfl hq.symm
  rw [position,hs] at hxy
  exact congrArg (down G.g) hxy

theorem graph_at (S : SmoothPatch K p) : ∃ A : GraphView K p, A.Covers := by
  obtain ⟨i,hi⟩ := chart_cover p
  obtain ⟨T,hn⟩ := S.choose_axis i hi
  obtain ⟨G⟩ := S.affine_graph i hi T hn
  exact ⟨_, S.graphView_covers i T G hi⟩

end SmoothPatch

theorem SmoothLeviFlat.local_graph (h : SmoothLeviFlat K) (hp : p ∈ K) :
    ∃ A : GraphView K p, A.Covers := by
  obtain ⟨S⟩ := h.patches p hp
  exact S.graph_at

end Levi.CP2
