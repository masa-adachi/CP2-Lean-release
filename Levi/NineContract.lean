import Levi.NineGauge
import Levi.NineMatch
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Contraction of the recentered vertical coordinate

At the matching point the numerator of Y vanishes, so only the value
of the new holomorphic gauge at the center enters the first derivative.
Its norm absorbs exactly the conormal multiplier from the overlap.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {r : Data}

private theorem dest_deriv (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    HasDerivAt (dest A B r) (r.2.2 • dw A B (pt A r.1)) 0 := by
  have hl : HasDerivAt (line A r) ((0,r.2.2) : D₂) 0 := by
    apply (hasDerivAt_const (0 : ℂ) r.1.1).prodMk
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul r.2.2).const_add (A.f r.1))
  have hd := analytic_trans hA hB m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq
  have hc := hd.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (line_zero A r).symm
  rw [show ((0,r.2.2) : D₂) = r.2.2 • ((0,1) : D₂) by simp,map_smul] at hc
  exact hc

theorem Y_deriv (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    deriv (Y A B r) 0 = scale A B (pt A r.1) (graphSlope B.f r.2.1) * r.2.2 /
      (len (normal B r.2.1) : ℂ) := by
  let D := r.2.2 • dw A B (pt A r.1)
  have hd := dest_deriv hA hB m
  have hz : HasDerivAt (Z A B r) D.1 0 :=
    (hasFDerivAt_fst.comp_hasDerivAt 0 hd).sub_const _
  have hw : HasDerivAt (fun w => (dest A B r w).2) D.2 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hb := m.b.self_of_nhds
  have hg : DifferentiableAt ℂ (gauge B r.2.1) 0 :=
    gauge_diff hB (by rw [shift_zero]; exact hb)
  have hden := hg.hasDerivAt.comp_of_eq 0 hz m.Z_zero.symm
  have hne : (gauge B r.2.1 ∘ Z A B r) 0 ≠ 0 := by
    rw [Function.comp_apply,m.Z_zero]
    exact gauge_ne hB hb
  have hp : HasDerivAt (fun z => B.f (z,r.2.1.2)) (graphSlope B.f r.2.1) r.2.1.1 :=
    ((B.graph.hol _ hb.1.2).differentiableAt (isOpen_ball.mem_nhds hb.1.1)).hasDerivAt
  have hm : HasDerivAt (fun w => B.f (middle A B r w)) (graphSlope B.f r.2.1 * D.1) 0 :=
    hp.comp_of_eq 0 (hz.const_add r.2.1.1) (by rw [m.Z_zero,add_zero])
  have hn : (dest A B r 0).2 - B.f (middle A B r 0) = 0 := by
    rw [m.dest_zero,middle,m.Z_zero,shift_zero]
    exact sub_self _
  change deriv (fun w => ((dest A B r w).2 - B.f (middle A B r w)) /
    (gauge B r.2.1 ∘ Z A B r) w) 0 = _
  rw [((hw.sub hm).div hden hne).deriv,hn,zero_mul,sub_zero,sq,
    mul_div_mul_right _ _ hne,Function.comp_apply,m.Z_zero,gauge_zero hB hb]
  simp only [scale,D,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  ring

theorem derivative_lt (hA : Strong A) (hB : Strong B) (m : admissible A B r) :
    ‖deriv (Y A B r) 0‖ < 1 := by
  have hb := m.1.b.self_of_nhds.2.1
  have hn := normal_change hA hB m.1.a.self_of_nhds.2.1 hb m.1.eq m.1.slope
  have hp := len_pos (normal_ne hB hb)
  rw [Y_deriv hA hB m.1,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    div_lt_one hp,hn,len_smul]
  exact mul_lt_mul_of_pos_left m.2 (norm_pos_iff.mpr m.1.scale_ne)

end Levi.CP2.Nine
