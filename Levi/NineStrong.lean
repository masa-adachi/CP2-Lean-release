import Levi.NineDefs
import Levi.ContactReduction

/-!
# Analytic adapted coordinates for the finite cover

The chart and its inverse are compositions of projective chart changes,
affine maps, and the shear by the central plaque. Analyticity of the
shear only uses holomorphy in the plaque direction.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Metric Param

variable {g : X → ℂ} {a : ℝ} {K : Set P} {p : P}
    {i : Fin 3} {T : D₂ ≃L[ℂ] D₂}
    {hg : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a)}

private theorem shear_coordinate (hz : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a))
    {z : D₂} (h : z.1 ∈ ball (0:ℂ) a) :
    AnalyticAt ℂ (fun u : D₂ => g (u.1,0)) z :=
  (hz.analyticAt (isOpen_ball.mem_nhds h)).comp analyticAt_fst

private theorem adjusted_hol (x : P) (hx : x ∈ (adjusted i p T hg).source)
    (j : Fin 3) (hj : x ∈ (chart j).source) :
    AnalyticAt ℂ (adjusted i p T hg ∘ (chart j).symm) (chart j x) := by
  let b := centered T (chart i p) ∘ chart i ∘ (chart j).symm
  have hc : AnalyticAt ℂ b (chart j x) :=
    (T.toContinuousLinearMap.analyticAt _ |>.comp (chart_transition j i x hj hx.1.1)).sub
      analyticAt_const
  have hz : (b (chart j x)).1 ∈ ball (0:ℂ) a := by
    unfold b
    rw [Function.comp_apply,Function.comp_apply,(chart j).left_inv hj]
    exact hx.2.1
  have hd : AnalyticAt ℂ (down g) (b (chart j x)) :=
    analyticAt_fst.prod (analyticAt_snd.sub (shear_coordinate hg hz))
  exact hd.comp hc

private theorem adjusted_inv_hol (z : D₂) (hz : z ∈ (adjusted i p T hg).target)
    (j : Fin 3) (hj : (adjusted i p T hg).symm z ∈ (chart j).source) :
    AnalyticAt ℂ (chart j ∘ (adjusted i p T hg).symm) z := by
  let b := (centered T (chart i p)).symm ∘ up g
  have hu : AnalyticAt ℂ (up g) z :=
    analyticAt_fst.prod (analyticAt_snd.add (shear_coordinate hg hz.1.1))
  have hc : AnalyticAt ℂ b z :=
    (T.symm.toContinuousLinearMap.analyticAt _).comp (hu.add analyticAt_const)
  have hi : (chart i).symm (b z) ∈ (chart i).source := (chart i).map_target (mem_univ _)
  have hh := chart_transition i j _ hi hj
  rw [(chart i).right_inv (show b z ∈ (chart i).target from mem_univ _)] at hh
  exact hh.comp hc

theorem framed {L : P → P} (S : SmoothPatch K p) (hl : ∀ q ∈ K, ConormalAt K q (L q)) :
    ∃ A : GraphView K p, Strong A ∧ A.Covers ∧ Nonempty (SlopeFrame A L) := by
  obtain ⟨i,hi⟩ := chart_cover p
  obtain ⟨T,hn⟩ := S.choose_axis i hi
  obtain ⟨G⟩ := S.affine_graph i hi T hn
  exact ⟨S.graphView i T G hi,⟨adjusted_hol,adjusted_inv_hol⟩,
    S.graphView_covers i T G hi,⟨S.adaptedFrame i T G hi hl⟩⟩

end Levi.CP2.Nine
