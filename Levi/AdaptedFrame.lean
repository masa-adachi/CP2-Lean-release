import Levi.AdaptedGraph
import Levi.AffineConormal

/-!
# Holomorphic slope frames from smooth patches

Undoing the shear adds the derivative of the central graph to the
slope. The line in the affine chart is then read off from a nonzero
tangent vector. This supplies the view and frame data of Prepared.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets

namespace Param
variable (i : Fin 3) (p : P) (T : D₂ ≃L[ℂ] D₂) (g : X → ℂ)

def location : D₂ → D₂ := (centered T (chart i p)).symm ∘ up g

def velocity (y : D₂ × ℂ) : D₂ :=
  T.symm (1,y.2 + deriv (fun z : ℂ => g (z,0)) y.1.1)

def dualLift (y : D₂ × ℂ) : Vec := con i (location i p T g y.1) (velocity T g y)

theorem velocity_ne (y : D₂ × ℂ) : velocity T g y ≠ 0 := by
  intro hz
  have he := T.symm.injective (hz.trans (map_zero _).symm)
  have h := congrArg Prod.fst he
  exact one_ne_zero h

theorem dualLift_ne (y : D₂ × ℂ) : dualLift i p T g y ≠ 0 :=
  con_ne _ _ (velocity_ne T g _)

theorem dualLift_diff {a : ℝ}
    (hg : DifferentiableOn ℂ (fun z : ℂ => g (z,0)) (ball 0 a))
    {z : D₂} (hz : z.1 ∈ ball (0 : ℂ) a) (v : ℂ) :
    DifferentiableAt ℂ (dualLift i p T g) (z,v) := by
  have hd : DifferentiableAt ℂ (location i p T g) z :=
    (centered_inv T _ _).comp _ (up_diff hg hz)
  have hv := (hg.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  have h₁ : DifferentiableAt ℂ (fun x : D₂ × ℂ => location i p T g x.1) (z,v) :=
    hd.comp (z,v) (f := Prod.fst) differentiableAt_fst
  have h₂ : DifferentiableAt ℂ (velocity T g) (z,v) :=
    (T.symm.differentiable _).comp _
      ((differentiableAt_const _).prodMk
        (differentiableAt_snd.add (hv.comp (z,v) (f := fun y : D₂ × ℂ => y.1.1) differentiableAt_fst.fst)))
  exact con_diff i h₁ h₂

theorem velocity_deriv {z : ℂ} {t : ℝ}
    (hg : DifferentiableAt ℂ (fun u => g (u,0)) z)
    (hs : DifferentiableAt ℂ (fun u => straight g (u,t)) z) :
    HasDerivAt (fun u => location i p T g (u,straight g (u,t)))
      (velocity T g ((z,straight g (z,t)),graphSlope (straight g) (z,t))) z := by
  have h := ((hasDerivAt_id z).prodMk (hs.hasDerivAt.add hg.hasDerivAt)).add_const (T (chart i p))
  exact T.symm.hasFDerivAt.comp_hasDerivAt _ h

theorem conormal_eq {K : Set P} {q l : P} (hc : ConormalAt K q l)
    {γ : ℂ → D₂} {z : ℂ} {w : D₂} (hw : w ≠ 0) (hd : HasDerivAt γ w z)
    (he : (chart i).symm (γ z) = q) (hk : ∀ᶠ u in 𝓝 z, (chart i).symm (γ u) ∈ K) :
    point (con i (γ z) w) = l := by
  have hq : q ∈ K := he ▸ hk.self_of_nhds
  refine con_unique i _ hw _ (he.symm ▸ hc.incident hq) ?_
  intro v hv he'
  have h := hc.affine i hd.differentiableAt he hk v hv he'
  have h₁ := hd.hasFDerivAt.fst.hasDerivAt.deriv
  have h₂ := hd.hasFDerivAt.snd.hasDerivAt.deriv
  simp at h₁ h₂
  rw [h₁,h₂] at h
  exact h

end Param

open Param
variable {K : Set P} {L : P → P} {p : P}

namespace SmoothPatch
variable (S : SmoothPatch K p) (i : Fin 3) (T : D₂ ≃L[ℂ] D₂)
    (G : PlaqueGraph (fun q => (S.position i T q).1)
      (fun q => (S.position i T q).2) (S.parameter i T))
    (hi : p ∈ (chart i).source)

theorem read_slope (hl : ∀ q ∈ K, ConormalAt K q (L q)) :
    ∀ᶠ y : X in 𝓝 0,
      point (dualLift i p T G.g ((y.1,straight G.g y),graphSlope (straight G.g) y)) =
        L ((S.graphView i T G hi).e.symm (y.1,straight G.g y)) := by
  let A := S.graphView i T G hi
  have hb : ∀ᶠ y : X in 𝓝 0, y ∈ graphBox G.a G.b :=
    (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self G.graph.ha,mem_ball_self G.graph.hb⟩
  filter_upwards [hb,A.inside.eventually_nhds] with y hy hs
  have hc := hl _ hs.self_of_nhds
  have h₁ := G.hol.differentiableAt (isOpen_ball.mem_nhds hy.1)
  have h₂ := (G.graph.hol y.2 hy.2).differentiableAt (isOpen_ball.mem_nhds hy.1)
  refine conormal_eq i hc (velocity_ne T G.g _) (velocity_deriv i p T G.g h₁ h₂) rfl ?_
  have ht : Tendsto (fun u => (u,y.2)) (𝓝 y.1) (𝓝 y) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  exact ht.eventually hs

def adaptedFrame (hl : ∀ q ∈ K, ConormalAt K q (L q)) :
    SlopeFrame (S.graphView i T G hi) L where
  read := point ∘ dualLift i p T G.g
  incident z _ v := con_incident i _ (velocity_ne T G.g (z,v))
  cont z hz v := (continuousAt_point (dualLift_ne i p T G.g _)).comp
    (dualLift_diff i p T G.g G.hol hz.1.1 v).continuousAt
  hol z hz v j hj := (chart_point_diff (dualLift_ne i p T G.g _) j hj).comp _
    (dualLift_diff i p T G.g G.hol hz.1.1 v)
  cover r hr := by
    let A := S.graphView i T G hi
    obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp (S.read_slope i T G hi hl)
    filter_upwards [S.graphView_covers i T G hi (min r d) (lt_min hr hd),
      A.e.open_source.mem_nhds A.src] with x hx hx' hk
    obtain ⟨z,hz,t,ht,he'⟩ := hx hk
    have hz' := lt_min_iff.mp (mem_ball.mp hz)
    have ht' := lt_min_iff.mp (mem_ball.mp ht)
    refine ⟨z,mem_ball.mpr hz'.1,t,mem_ball.mpr ht'.1,he',?_⟩
    have heq := he (y := (z,t)) (by rw [Prod.dist_eq]; exact max_lt hz'.2 ht'.2)
    have hinv : A.e.symm (z,straight G.g (z,t)) = x :=
      (congrArg A.e.symm he'.symm).trans (A.e.left_inv hx')
    rw [he']
    exact heq.trans (congrArg L hinv)

theorem framed_at (S : SmoothPatch K p) (hl : ∀ q ∈ K, ConormalAt K q (L q)) :
    ∃ A : GraphView K p, Nonempty (SlopeFrame A L) := by
  obtain ⟨i,hi⟩ := chart_cover p
  obtain ⟨T,hn⟩ := S.choose_axis i hi
  obtain ⟨G⟩ := S.affine_graph i hi T hn
  exact ⟨_,⟨S.adaptedFrame i T G hi hl⟩⟩

end SmoothPatch

/-- The same projective conormal works in all the adapted charts.
No transition estimates are required to choose the views and frames. -/
theorem SmoothLeviFlat.framed (h : SmoothLeviFlat K) :
    ∃ L : P → P, Carries K L ∧ (∀ p ∈ K, Incident p (L p) ∧ ConormalAt K p (L p)) ∧
      ∃ view : ∀ p : K, GraphView K p, Nonempty (∀ p : K, SlopeFrame (view p) L) := by
  obtain ⟨L,hc,hl⟩ := h.exists_conormal
  refine ⟨L,hc,hl,?_⟩
  have hf (p : K) : ∃ A : GraphView K p, Nonempty (SlopeFrame A L) := by
    obtain ⟨S⟩ := h.patches p p.property
    exact S.framed_at (fun q hq => (hl q hq).2)
  choose A ha using hf
  exact ⟨A,⟨fun p => Classical.choice (ha p)⟩⟩

end Levi.CP2
