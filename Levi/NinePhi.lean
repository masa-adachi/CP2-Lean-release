import Levi.NineBasic

/-!
# Regularity of the fractional linear change of slope

The base data include real transverse coordinates, so joint continuity
is required but joint holomorphy is used only in the vertical and slope
variables. The nonvanishing derivative at the chosen overlap suffices.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {r : Data}

private theorem line_cont (m : Match A B r) :
    ContinuousAt (fun p : Data × ℂ => line A p.1 p.2) (r,0) := by
  have h := (cont_pt m.a.self_of_nhds.1).snd.comp (x := ((r,0):Data × ℂ))
    (f := fun p : Data × ℂ => p.1.1) continuousAt_fst.fst
  exact continuousAt_fst.fst.fst.prodMk (h.add
    (continuousAt_fst.snd.snd.mul continuousAt_snd))

private theorem through_line (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    AnalyticAt ℂ (tr A B) (line A r 0) := by
  rw [line_zero]
  exact analytic_trans hA hB m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq

private theorem mid_eq (m : Match A B r) : middle A B r 0 = r.2.1 := by
  have h := tr_eq m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq
  rw [middle,Z,dest,line_zero,h]
  simp only [pt,sub_self,shift_zero]

private theorem mid_cont (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ContinuousAt (fun p : Data × ℂ => middle A B p.1 p.2) (r,0) := by
  have hc := (through_line hA hB m).continuousAt.comp
    (f := fun p : Data × ℂ => line A p.1 p.2) (line_cont m)
  have hz : ContinuousAt (fun p : Data × ℂ => Z A B p.1 p.2) (r,0) :=
    hc.fst.sub continuousAt_fst.snd.fst.fst
  exact continuous_shift.continuousAt.comp
    (f := fun p : Data × ℂ => (p.1.2.1,Z A B p.1 p.2))
    (continuousAt_fst.snd.fst.prodMk hz)

private theorem ratio_cont (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ContinuousAt (fun p : Data × ℂ => den A B p.1 p.2) (r,0) ∧
    ContinuousAt (fun p : Data × ℂ => den1 A B p.1 p.2) (r,0) ∧
    ContinuousAt (fun p : Data × ℂ => num A B p.1 p.2) (r,0) ∧
    ContinuousAt (fun p : Data × ℂ => num1 A B p.1 p.2) (r,0) := by
  have h := (through_line hA hB m).fderiv.continuousAt.comp
    (f := fun p : Data × ℂ => line A p.1 p.2) (line_cont m)
  have hz : ContinuousAt (fun p : Data × ℂ => dz A B (line A p.1 p.2)) (r,0) :=
    ((ContinuousLinearMap.apply ℂ D₂ (1,0)).continuous.continuousAt).comp h
  have hw : ContinuousAt (fun p : Data × ℂ => dw A B (line A p.1 p.2)) (r,0) :=
    ((ContinuousLinearMap.apply ℂ D₂ (0,1)).continuous.continuousAt).comp h
  have hb : middle A B r 0 ∈ graphBox B.a B.b := by
    rw [mid_eq m]
    exact m.b.self_of_nhds.1
  have ht : ContinuousAt (fun p : Data × ℂ => midSlope A B p.1 p.2) (r,0) :=
    (cont_slope hb).comp (f := fun p : Data × ℂ => middle A B p.1 p.2) (mid_cont hA hB m)
  have hs : ContinuousAt (fun p : Data × ℂ => graphSlope A.f p.1.1) (r,0) :=
    (cont_slope m.a.self_of_nhds.1).comp (x := ((r,0):Data × ℂ))
      (f := fun p : Data × ℂ => p.1.1) continuousAt_fst.fst
  have hd := hw.snd.sub (ht.mul hw.fst)
  exact ⟨hd,hw.fst.neg,((ht.mul hz.fst).sub hz.snd).sub (hs.mul hd),
    hz.fst.sub (hs.mul hw.fst.neg)⟩

private theorem ratio_diff (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0),
      DifferentiableAt ℂ (den A B p.1) p.2 ∧
      DifferentiableAt ℂ (den1 A B p.1) p.2 ∧
      DifferentiableAt ℂ (num A B p.1) p.2 ∧
      DifferentiableAt ℂ (num1 A B p.1) p.2 := by
  have hb : middle A B r 0 ∈ graphBox B.a B.b := by
    rw [mid_eq m]
    exact m.b.self_of_nhds.1
  filter_upwards [(line_cont m).tendsto.eventually (through_line hA hB m).eventually_analyticAt,
    (mid_cont hA hB m).preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds hb)]
    with ⟨d,w⟩ ht ht'
  change AnalyticAt ℂ (tr A B) (line A d w) at ht
  change middle A B d w ∈ graphBox B.a B.b at ht'
  have hl : DifferentiableAt ℂ (line A d) w :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).add
      (differentiableAt_id.const_mul _))
  have h := ht.fderiv.differentiableAt.comp w hl
  have hz : DifferentiableAt ℂ (fun t => dz A B (line A d t)) w :=
    h.clm_apply (differentiableAt_const _)
  have hw : DifferentiableAt ℂ (fun t => dw A B (line A d t)) w :=
    h.clm_apply (differentiableAt_const _)
  have hZ : DifferentiableAt ℂ (Z A B d) w :=
    (ht.differentiableAt.comp w hl).fst.sub_const _
  have hs : DifferentiableAt ℂ (midSlope A B d) w :=
    ((plaqueSlope_holomorphic isOpen_ball B.graph.hol ht'.2).differentiableAt
      (isOpen_ball.mem_nhds ht'.1)).comp w (f := fun t => d.2.1.1 + Z A B d t)
      (hZ.const_add d.2.1.1)
  have hd := hw.snd.sub (hs.mul hw.fst)
  exact ⟨hd,hw.fst.neg,((hs.mul hz.fst).sub hz.snd).sub (hd.const_mul (graphSlope A.f d.1)),
    hz.fst.sub (hw.fst.neg.const_mul (graphSlope A.f d.1))⟩

theorem ratio_analytic (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    AnalyticAt ℂ (den A B r) 0 ∧ AnalyticAt ℂ (den1 A B r) 0 ∧
    AnalyticAt ℂ (num A B r) 0 ∧ AnalyticAt ℂ (num1 A B r) 0 := by
  have h : Tendsto (fun z : ℂ => (r,z)) (𝓝 0) (𝓝 (r,0)) :=
    continuousAt_const.prodMk continuousAt_id
  have hd := h.eventually (ratio_diff hA hB m)
  simp only [Complex.analyticAt_iff_eventually_differentiableAt]
  exact ⟨hd.mono (fun _ e => e.1),hd.mono (fun _ e => e.2.1),
    hd.mono (fun _ e => e.2.2.1),hd.mono (fun _ e => e.2.2.2)⟩

theorem phi_reg (hA : Strong A) (hB : Strong B) (m : Match A B r)
    (hne : den A B r 0 ≠ 0) :
    ContinuousAt (fun p : Data × D₂ => phi A B p.1 p.2) (r,0) ∧
    (∀ᶠ p : Data × D₂ in 𝓝 (r,0), DifferentiableAt ℂ (phi A B p.1) p.2) := by
  obtain ⟨ha,hb,hc,hd⟩ := ratio_cont hA hB m
  have hp : ContinuousAt (fun p : Data × D₂ => (p.1,p.2.1)) (r,0) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  have lift (f : Data → ℂ → ℂ)
      (h : ContinuousAt (fun p : Data × ℂ => f p.1 p.2) (r,0)) :
      ContinuousAt (fun p : Data × D₂ => f p.1 p.2.1) (r,0) :=
    h.comp (x := ((r,0):Data × D₂)) (f := fun p : Data × D₂ => (p.1,p.2.1)) hp
  have he := (lift _ ha).add ((lift _ hb).mul continuousAt_snd.snd)
  have hn : den A B r 0 + den1 A B r 0 * 0 ≠ 0 := by simpa using hne
  refine ⟨((lift _ hc).add ((lift _ hd).mul continuousAt_snd.snd)).div he hn,?_⟩
  filter_upwards [hp.tendsto.eventually (ratio_diff hA hB m),he.eventually_ne hn]
    with ⟨d,y,v⟩ h hh
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have hy : DifferentiableAt ℂ (fun z : D₂ => z.1) (y,v) := differentiableAt_fst
  have hv : DifferentiableAt ℂ (fun z : D₂ => z.2) (y,v) := differentiableAt_snd
  have hn' := (h₂.comp (y,v) hy).add ((h₃.comp (y,v) hy).mul hv)
  have hd' := (h₀.comp (y,v) hy).add ((h₁.comp (y,v) hy).mul hv)
  unfold phi ratio
  simp only [div_eq_mul_inv]
  refine hn'.mul (hd'.inv ?_)
  exact hh

end Levi.CP2.Nine
