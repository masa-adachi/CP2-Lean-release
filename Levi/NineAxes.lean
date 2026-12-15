import Levi.NineGauge
import Levi.NineBounds

/-! # Variation of the transverse disk under normalized changes of chart

The scale on the old disk is constant, fixed by the point on its circle.
The scale on the new disk moves holomorphically along the new central plaque.
We prove joint continuity while differentiating only the disk variable.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {r : Data}

private theorem line_regular (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0), ContinuousAt (fun p : Data × ℂ => line A p.1 p.2) p := by
  have ht : Tendsto (fun p : Data × ℂ => p.1.1) (𝓝 (r,0)) (𝓝 r.1) :=
    continuousAt_fst.fst.tendsto
  filter_upwards [ht.eventually m.a] with p hp
  exact continuousAt_fst.fst.fst.prodMk (((cont_pt hp.1).snd.comp (x := p)
    (f := fun u : Data × ℂ => u.1.1) continuousAt_fst.fst).add
      (continuousAt_fst.snd.snd.mul continuousAt_snd))

private theorem dest_regular (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0),
      DifferentiableAt ℂ (dest A B p.1) p.2 ∧
      ContinuousAt (fun p : Data × ℂ => dest A B p.1 p.2) p := by
  have ha : AnalyticAt ℂ (tr A B) (line A r 0) := by
    rw [line_zero]
    exact analytic_trans hA hB m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq
  have hline := line_regular m
  filter_upwards [hline,hline.self_of_nhds.tendsto.eventually ha.eventually_analyticAt] with p hp h
  have hl : DifferentiableAt ℂ (line A p.1) p.2 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).add
      ((differentiableAt_const _).mul differentiableAt_id))
  exact ⟨h.differentiableAt.comp _ hl,
    h.continuousAt.comp (x := p) (f := fun u : Data × ℂ => line A u.1 u.2) hp⟩

theorem Z_regular (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0),
      DifferentiableAt ℂ (Z A B p.1) p.2 ∧
      ContinuousAt (fun p : Data × ℂ => Z A B p.1 p.2) p :=
  (dest_regular hA hB m).mono fun _ h =>
    ⟨h.1.fst.sub_const _,h.2.fst.sub continuousAt_fst.snd.fst.fst⟩

/-- At a matching pair the shifted center lies in the new graph domain and
its normalizing factor is nonzero. Both facts persist under perturbation. -/
private theorem shifted_gauge (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0),
      good B (middle A B p.1 p.2) ∧
      ContinuousAt (fun u : Data × ℂ => middle A B u.1 u.2) p ∧
      ContinuousAt (fun u : Data × ℂ => gauge B u.1.2.1 (Z A B u.1 u.2)) p ∧
      gauge B p.1.2.1 (Z A B p.1 p.2) ≠ 0 := by
  let b := fun p : Data × ℂ => (p.1.2.1,Z A B p.1 p.2)
  have hb : ∀ᶠ p : Data × ℂ in 𝓝 (r,0), ContinuousAt b p :=
    (Z_regular hA hB m).mono fun p h => continuousAt_fst.snd.fst.prodMk h.2
  have hm : ∀ᶠ p : Data × ℂ in 𝓝 (r,0), ContinuousAt (fun u : Data × ℂ =>
      middle A B u.1 u.2) p := hb.mono fun p h =>
    continuous_shift.continuousAt.comp (f := b) h
  have hg : ∀ᶠ p : Data × ℂ in 𝓝 (r,0), good B (middle A B p.1 p.2) := by
    apply hm.self_of_nhds.tendsto.eventually
    simp only [middle,m.Z_zero,shift_zero]
    exact m.b
  have hc : ∀ᶠ p : Data × ℂ in 𝓝 (r,0), ContinuousAt (fun u : Data × ℂ =>
      gauge B u.1.2.1 (Z A B u.1 u.2)) p := by
    have ht : Tendsto (fun p : Data × ℂ => p.1.2.1) (𝓝 (r,0)) (𝓝 r.2.1) :=
      continuousAt_fst.snd.fst.tendsto
    filter_upwards [hb,hg,ht.eventually m.b] with p hp hf hq
    exact (gauge_cont hB hq hf).comp (x := p) (f := b) hp
  have hn : gauge B r.2.1 (Z A B r 0) ≠ 0 := by
    rw [m.Z_zero]; exact gauge_ne hB m.b.self_of_nhds
  exact hg.and (hm.and (hc.and (hc.self_of_nhds.eventually_ne hn)))

theorem Y_regular (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    ∀ᶠ p : Data × ℂ in 𝓝 (r,0),
      DifferentiableAt ℂ (Y A B p.1) p.2 ∧
      ContinuousAt (fun p : Data × ℂ => Y A B p.1 p.2) p := by
  filter_upwards [dest_regular hA hB m,Z_regular hA hB m,shifted_gauge hA hB m]
    with p hd hz hshift
  obtain ⟨hg',hm',hc',hn'⟩ := hshift
  have hf : DifferentiableAt ℂ (fun w => B.f (middle A B p.1 w)) p.2 := by
    have hl := (B.graph.hol _ hg'.1.2).differentiableAt (isOpen_ball.mem_nhds hg'.1.1)
    exact hl.comp p.2 (f := fun w => p.1.2.1.1 + Z A B p.1 w)
      ((differentiableAt_const _).add hz.1)
  have hu := (gauge_diff (q := p.1.2.1) (z := Z A B p.1 p.2) hB hg').comp p.2 hz.1
  exact ⟨(hd.1.snd.sub hf).div hu hn',
    (hd.2.snd.sub ((cont_pt hg'.1).snd.comp (f := fun u : Data × ℂ =>
      middle A B u.1 u.2) hm')).div hc' hn'⟩

theorem axes_analytic (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    AnalyticAt ℂ (Z A B r) 0 ∧ AnalyticAt ℂ (Y A B r) 0 := by
  have ht : Tendsto (fun w : ℂ => (r,w)) (𝓝 0) (𝓝 (r,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply And.intro
  · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((ht.eventually (Z_regular hA hB m)).mono fun _ h => h.1)
  · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((ht.eventually (Y_regular hA hB m)).mono fun _ h => h.1)

end Levi.CP2.Nine
