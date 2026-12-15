import Levi.Algebraicity
import Levi.ProjectiveFoliation

/-!
# Compact leaves are contained in projective algebraic curves

A compact leaf has only one plaque locally. Around each of its points
we center a holomorphic lift of that plaque, normalize the lift at the
center and shrink the parameter disc. Compactness gives the cover used
in the interpolation argument of `Algebraicity`.
-/

noncomputable section
namespace Levi.CP2

open Set Filter Topology
open Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {x p : P} {K : Set P}

/-- A local parametrization of the part of K near p by a homogeneous lift. -/
structure CurveGerm (K : Set P) (p : P) where
  g : ℂ → Vec
  coord : P → ℂ
  hol : AnalyticAt ℂ g 0
  along : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ h : g z ≠ 0, mk (g z) h ∈ K
  cont : ContinuousAt coord p
  center : coord p = 0
  recover : ∀ᶠ q in 𝓝 p, q ∈ K → ∃ h : g (coord q) ≠ 0, mk (g (coord q)) h = q

theorem LiftedBoxes.curveGerm (h : LiftedBoxes B) (sat : B.atlas.Saturated K)
    (hp : p ∈ K) (single : B.atlas.SinglePlaque K p) : Nonempty (CurveGerm K p) := by
  obtain ⟨i,hi,V,ho,hv,hu⟩ := single
  obtain ⟨v,ha,he⟩ := h i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
  let t := fun q : P => (B.e i q).1 - (B.e i p).1
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hm := ht.eventually he
  have hc := (B.e i).continuousAt hi
  refine ⟨⟨v ∘ γ, t, AnalyticAt.comp (f := γ) (by rwa [hz]) hg, ?_,
    hc.fst.sub continuousAt_const, sub_self _, ?_⟩⟩
  · have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
      ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
    filter_upwards [hm,him] with z hzm hzt
    obtain ⟨hn,he'⟩ := hzm
    refine ⟨hn, ?_⟩
    simp only [Function.comp_apply, he']
    apply sat hp
    refine B.atlas.step_leaf ⟨i, hi, (B.e i).map_target hzt, ?_⟩
    change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
    rw [(B.e i).right_inv hzt]
  · have hV : ∀ᶠ q in 𝓝 p, (B.e i q).2 ∈ V :=
      hc.snd.preimage_mem_nhds (ho.mem_nhds hv)
    filter_upwards [(B.e i).open_source.eventually_mem hi, hV, hc.tendsto.eventually he]
      with q hq hqv hqe
    intro hqK
    have et : (B.e i q).2 = (B.e i p).2 := hu _ hqv ⟨q, ⟨hq,hqK⟩, rfl⟩
    have eq : γ (t q) = B.e i q :=
      Prod.ext (add_sub_cancel _ _) et.symm
    obtain ⟨hn,hnq⟩ := hqe
    simp only [Function.comp_apply,eq]
    exact ⟨hn,hnq.trans ((B.e i).left_inv hq)⟩

/-- The full closed disc stays in K and its half disc covers a neighborhood
of p relative to K. -/
structure CurvePatch (K : Set P) (p : P) where
  u : ℂ → Vec
  U : Set P
  isOpen : IsOpen U
  mem : p ∈ U
  hol : DifferentiableOn ℂ u (Metric.closedBall 0 1)
  lower : ∀ z, ‖z‖ ≤ 1 → 1/2 ≤ ‖u z‖
  upper : ∀ z, ‖z‖ ≤ 1 → ‖u z‖ ≤ 2
  inside : ∀ z, ‖z‖ ≤ 1 → ∃ h : u z ≠ 0, mk (u z) h ∈ K
  cover : ∀ q ∈ U, q ∈ K → ∃ z, ‖z‖ ≤ 1/2 ∧ ∃ h : u z ≠ 0, mk (u z) h = q

theorem CurveGerm.patch (G : CurveGerm K p) : Nonempty (CurvePatch K p) := by
  let c : ℂ := (‖G.g 0‖ : ℂ)⁻¹
  have hn := norm_ne_zero_iff.mpr G.along.self_of_nhds.choose
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  let f := fun z : ℂ => c • G.g z
  have he (z : ℂ) (hz : G.g z ≠ 0) : ∃ h : f z ≠ 0, CP2.mk (f z) h = CP2.mk (G.g z) hz :=
    ⟨smul_ne_zero hc hz, Subtype.ext (proj_smul _ hc)⟩
  have hf : AnalyticAt ℂ f 0 := (analyticAt_const (v := c)).smul G.hol
  have h1 : ‖f 0‖ = 1 := by
    rw [show f 0 = c • G.g 0 from rfl, norm_smul]
    simp only [c,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  have lo : ∀ᶠ z in 𝓝 (0 : ℂ), 1/2 < ‖f z‖ :=
    (continuousAt_const (y := (1/2 : ℝ))).eventually_lt hf.continuousAt.norm (by rw [h1]; norm_num)
  have up : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < 2 :=
    hf.continuousAt.norm.eventually_lt (continuousAt_const (y := (2 : ℝ))) (by rw [h1]; norm_num)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (lo.and (up.and G.along)))
  let a : ℂ := ((r/2 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have small (z : ℂ) (hz : ‖z‖ ≤ 1) : dist (a*z) 0 < r := by
    rw [dist_zero_right,norm_mul,show ‖a‖ = r/2 by
      rw [show a = ((r/2 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    exact (mul_le_of_le_one_right (by positivity) hz).trans_lt (by linarith)
  have hs : ∀ᶠ q in 𝓝 p, ‖G.coord q / a‖ < 1/2 :=
    (G.cont.div_const a).norm.eventually_lt (continuousAt_const (y := (1/2 : ℝ)))
      (by simp [G.center])
  obtain ⟨U,hU,hop,hp⟩ := eventually_nhds_iff.mp (hs.and G.recover)
  refine ⟨⟨fun z => f (a*z), U, hop, hp, ?_,
    fun z hz => (hr' (small z hz)).2.1.le,
    fun z hz => (hr' (small z hz)).2.2.1.le, ?_, ?_⟩⟩
  · intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    exact ((hr' (small z hz')).1.differentiableAt.comp z
      (differentiableAt_id.const_mul a)).differentiableWithinAt
  · intro z hz
    obtain ⟨h,hk⟩ := (hr' (small z hz)).2.2.2
    obtain ⟨h',eq⟩ := he _ h
    exact ⟨h', by rwa [eq]⟩
  · intro q hq hqK
    obtain ⟨hz,heq⟩ := hU q hq
    obtain ⟨h,hk⟩ := heq hqK
    obtain ⟨h',eq⟩ := he _ h
    refine ⟨G.coord q / a,hz.le,?_⟩
    simp only [mul_div_cancel₀ _ ha]
    exact ⟨h',eq.trans hk⟩

/-- Compactness selects finitely many of the small patches. -/
theorem finite_disc_cover (hc : IsCompact K)
    (g : ∀ p ∈ K, Nonempty (CurveGerm K p)) :
    ∃ s : Finset K, Nonempty (DiscCover K ↥s) := by
  classical
  let V : ∀ p : K, CurvePatch K p.val := fun p => (g p.val p.property).some.patch.some
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun p => (V p).U) (fun p => (V p).isOpen)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(V ⟨p,hp⟩).mem⟩)
  refine ⟨s,⟨⟨fun i => (V i.val).u,fun i => (V i.val).hol,fun i => (V i.val).lower,
    fun i => (V i.val).upper,fun i => (V i.val).inside,?_⟩⟩⟩
  intro p hp
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hs hp)
  obtain ⟨hq',hqp⟩ := mem_iUnion.mp hq
  exact ⟨⟨q,hq'⟩, (V q).cover p hqp hp⟩

/-- Every compact embedded regular leaf is contained in the zero set
of a nonzero homogeneous polynomial of positive degree. -/
theorem LiftedBoxes.compactLeaf_algebraic (h : LiftedBoxes B) (hx : B.atlas.CompactLeaf x) :
    ∃ (d : ℕ) (F : Vec → ℂ), Differentiable ℂ F ∧ (∀ v, AnalyticAt ℂ F v) ∧
      (∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v) ∧ (∃ v, F v ≠ 0) ∧
      ∀ v (hv : v ≠ 0), mk v hv ∈ B.atlas.leaf x → F v = 0 := by
  obtain ⟨_, ⟨C⟩⟩ := finite_disc_cover hx.2.1
    (fun p hp => h.curveGerm (B.atlas.leaf_saturated x) hp (hx.2.2 p hp))
  exact C.algebraic hx.2.1 ⟨x,B.atlas.self_leaf hx.1⟩

end Levi.CP2
