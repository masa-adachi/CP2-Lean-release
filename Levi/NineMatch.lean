import Levi.NineBasic
import Levi.NineOverlap
import Levi.NineJet

/-!
# Formal compatibility on a matched pair of graph patches

Subtract the central slope in each patch and choose a holomorphic
vertical unit in the new patch. The change in slope is fractional
linear. Its denominator at the center is precisely the nonzero
multiplier of the conormal.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets Levi.Jets.Change

private theorem slope_ratio {a b c d t u l g : ℂ}
    (hne : d - t * b ≠ 0) (he : c + g * d = t * (a + g * b)) :
    g - l = ((u * a - c - l * (d - u * b)) + (a - l * (-b)) * (t - u)) /
      ((d - u * b) + (-b) * (t - u)) := by
  rw [show (d - u * b) + -b * (t - u) = d - t * b from by ring]
  apply (eq_div_iff hne).mpr
  linear_combination he

namespace Match
variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y}
    {r : Data} (m : Match A B r)

include m

private theorem tr_center : tr A B (pt A r.1) = pt B r.2.1 :=
  tr_eq m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq

private theorem center :
    scale A B (pt A r.1) (graphSlope B.f r.2.1) ≠ 0 ∧
    (dz A B (pt A r.1)).2 + graphSlope A.f r.1 * (dw A B (pt A r.1)).2 =
      graphSlope B.f r.2.1 * ((dz A B (pt A r.1)).1 + graphSlope A.f r.1 * (dw A B (pt A r.1)).1) := by
  obtain ⟨s,hs⟩ := m.b.self_of_nhds.2.2.2
  have e := (overlap m.a m.b m.eq hs).self_of_nhds
  have hp : ((tr A B (pt A r.1)).1,s (tr A B (pt A r.1))) = r.2.1 := by
    rw [m.tr_center,hs.1]
    rfl
  simpa only [hp] using e.2

theorem scale_ne : scale A B (pt A r.1) (graphSlope B.f r.2.1) ≠ 0 := m.center.1

theorem slope :
    (dz A B (pt A r.1)).2 + graphSlope A.f r.1 * (dw A B (pt A r.1)).2 =
      graphSlope B.f r.2.1 * ((dz A B (pt A r.1)).1 + graphSlope A.f r.1 * (dw A B (pt A r.1)).1) :=
  m.center.2

private theorem z_at_zero : Z A B r 0 = 0 := by
  rw [Z,dest,line_zero,m.tr_center]
  exact sub_self _

theorem den_ne : den A B r 0 ≠ 0 := by
  rw [den,midSlope,middle,m.z_at_zero,shift_zero,line_zero]
  exact m.scale_ne

private def curve (r : Data) (t : ℝ) : X := (r.1.1,r.1.2+t)

private theorem curve_at (t : ℝ) :
    line A r (arc A.f r.1 r.2.2 t) = pt A (curve r t) := by
  simp only [line,arc,curve,pt,mul_div_cancel₀ _ m.nz,add_sub_cancel]

private theorem after_arc :
    DifferentiableAt ℝ (fun t => dest A B r (arc A.f r.1 r.2.2 t)) 0 := by
  have h₀ : curve r 0 = r.1 := by simp [curve]
  have hi : DifferentiableAt ℝ (curve r) 0 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).add differentiableAt_id)
  have hn := m.a.self_of_nhds
  have hp : DifferentiableAt ℝ (pt A) (curve r 0) := by
    rw [h₀]
    exact differentiableAt_fst.prodMk ((A.graph.smooth.contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hn.1)).differentiableAt (by simp))
  have hc : A.e.symm (pt A r.1) ∈ B.e.source := by
    change loc A r.1 ∈ _
    rw [m.eq]
    exact B.e.map_target m.b.self_of_nhds.2.1
  have hd : DifferentiableAt ℝ (tr A B) ((pt A ∘ curve r) 0) := by
    rw [Function.comp_apply,h₀]
    exact (transition_diff hn.2.1 hc).restrictScalars ℝ
  simpa only [Function.comp_def,dest,m.curve_at] using hd.comp 0 (hp.comp 0 hi)

theorem compatible {h Y : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hn : h 0 ≠ 0)
    (hYeq : ∀ w, Y w = ((dest A B r w).2 - B.f (middle A B r w)) / h (Z A B r w))
    (hZ : AnalyticAt ℂ (Z A B r) 0) (hY : AnalyticAt ℂ Y 0)
    (ha : AnalyticAt ℂ (den A B r) 0) (hb : AnalyticAt ℂ (den1 A B r) 0)
    (hc : AnalyticAt ℂ (num A B r) 0) (hd : AnalyticAt ℂ (num1 A B r) 0) :
    Nonempty (Compatible (coeff A.f r.1 (graphSlope A.f r.1) r.2.2) (jets B.f r.2.1 h)
      (Z A B r) Y (phi A B r)) := by
  obtain ⟨s,hs⟩ := m.b.self_of_nhds.2.2.2
  let a := arc A.f r.1 r.2.2
  let b := fun t => dest A B r (a t)
  let v := fun t => s (b t) - r.2.1.2
  have ha₀ : a 0 = 0 := by simp [a,arc]
  have hb_arc (t : ℝ) : b t = tr A B (pt A (curve r t)) :=
    congrArg (tr A B) (m.curve_at t)
  have hb₀ : b 0 = pt B r.2.1 := by
    simp only [b,ha₀,dest,line_zero,m.tr_center]
  have hv₀ : v 0 = 0 := by simp only [v,hb₀,hs.1,sub_self]
  have hv : DifferentiableAt ℝ v 0 := by
    have hs' : DifferentiableAt ℝ s (b 0) := by rw [hb₀]; exact hs.2.1
    exact (hs'.comp (f := b) 0 m.after_arc).sub_const _
  have ht : Tendsto (curve r) (𝓝 0) (𝓝 r.1) := by
    simpa only [curve,add_zero,Prod.mk.eta] using
      (show Continuous (curve r) from continuous_const.prodMk
        (continuous_const.add continuous_id)).tendsto 0
  have ho := ht.eventually (overlap m.a m.b m.eq hs)
  have he (t : ℝ) :
      (r.2.1.1 + Z A B r (a t),r.2.1.2 + v t) = ((b t).1,s (b t)) := by
    simp only [v,b,Z,add_sub_cancel]
  refine scaled_compatible A.graph m.a.self_of_nhds.1 B.graph m.b.self_of_nhds.1
    m.nz hh hn hv₀ hv hZ hY m.z_at_zero ha hb hc hd m.den_ne ?_ ?_
  · have ht' : Tendsto (Z A B r ∘ a) (𝓝 0) (𝓝 0) := by
      have h0 : Z A B r (a 0) = 0 := by rw [ha₀,m.z_at_zero]
      rw [← h0]
      exact (m.after_arc.fst.sub_const _).continuousAt.tendsto
    filter_upwards [ho,ht'.eventually (hh.continuousAt.eventually_ne hn)] with t ht₁ ht₂
    change B.f (r.2.1.1 + Z A B r (a t),r.2.1.2 + v t) - B.f (middle A B r (a t)) =
      Y (a t) * h (Z A B r (a t))
    rw [he,hYeq,div_mul_cancel₀ _ (show h (Z A B r (a t)) ≠ 0 from ht₂)]
    exact congrArg (· - B.f (middle A B r (a t))) (show B.f ((b t).1,s (b t)) = (b t).2
      from by rw [hb_arc]; exact ht₁.1)
  · filter_upwards [ho] with t ht'
    change graphSlope A.f (curve r t) - graphSlope A.f r.1 =
      phi A B r (a t, graphSlope B.f (r.2.1.1 + Z A B r (a t),r.2.1.2 + v t) - midSlope A B r (a t))
    rw [he,hb_arc]
    simp only [phi,ratio,num,num1,den,den1,scale,show line A r (a t) = _ from m.curve_at t]
    exact slope_ratio ht'.2.1 ht'.2.2

end Match
end Levi.CP2.Nine
