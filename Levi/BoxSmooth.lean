import Levi.LocalGluing
import Levi.SourceVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth projective flow-box coordinates

The inverse box is holomorphic by hypothesis. Its vertical derivative
is nonzero by compatibility with the transverse differential on the cone.
Keeping the leaf parameter and one affine coordinate gives an auxiliary
holomorphic coordinate system. On its remaining complex line we can
apply the scalar reparametrization theorem to the continuous inverse.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox
open scoped Manifold ContDiff

private theorem plane_equiv (D : PlanePair →L[ℂ] PlanePair)
    (hk : ∀ v, D v = 0 → v = 0) :
    ∃ L : PlanePair ≃L[ℂ] PlanePair, D = (L : PlanePair →L[ℂ] PlanePair) := by
  have hi : Function.Injective D.toLinearMap := by
    intro u v huv
    apply sub_eq_zero.mp
    exact hk _ (by rw [map_sub]; exact sub_eq_zero.mpr huv)
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

private theorem select_projection {w : PlanePair} (hw : w ≠ 0) :
    ∃ (L T : PlanePair →L[ℂ] ℂ) (v : PlanePair), L w ≠ 0 ∧ L v = 0 ∧ T v ≠ 0 := by
  by_cases h : w.1 = 0
  · exact ⟨ContinuousLinearMap.snd _ _ _,ContinuousLinearMap.fst _ _ _,(1,0),
      fun h' => hw (Prod.ext h h'),rfl,one_ne_zero⟩
  · exact ⟨ContinuousLinearMap.fst _ _ _,ContinuousLinearMap.snd _ _ _,(0,1),
      h,rfl,one_ne_zero⟩

private theorem slice_parameter {f : PlanePair → PlanePair} {z : PlanePair}
    (hf : AnalyticAt ℂ f z) {L : PlanePair →L[ℂ] ℂ}
    (hL : L (fderiv ℂ f z (0,1)) ≠ 0) :
    ∃ r : ℂ → PlanePair, AnalyticAt ℂ r z.1 ∧
      ∀ᶠ q in 𝓝 z, L (f q) = L (f z) → r q.1 = q := by
  let k : PlanePair → PlanePair := fun q => (q.1,L (f q))
  let D := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (L.comp (fderiv ℂ f z))
  have hk : AnalyticAt ℂ k z := analyticAt_fst.prod ((L.analyticAt _).comp hf)
  have hd : HasFDerivAt k D z :=
    hasFDerivAt_fst.prodMk (L.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt)
  have hzero (v : PlanePair) (hv : D v = 0) : v = 0 := by
    have hv₁ : v.1 = 0 := congrArg Prod.fst hv
    have hv₂ : L (fderiv ℂ f z v) = 0 := congrArg Prod.snd hv
    have he : v = v.2 • ((0,1) : PlanePair) := by ext <;> simp [hv₁]
    rw [he,map_smul,map_smul] at hv₂
    rw [he,(smul_eq_zero.mp hv₂).resolve_right hL,zero_smul]
  obtain ⟨G,hG⟩ := plane_equiv D hzero
  have he := hd.fderiv.trans hG
  have hs := hk.hasStrictFDerivAt
  rw [he] at hs
  let e := hs.toPartialHomeomorph k
  have hu : z ∈ e.source := hs.mem_toPartialHomeomorph_source
  have ha : AnalyticAt ℂ (e.symm : PlanePair → PlanePair) (k z) :=
    e.analyticAt_symm' hu hk he
  refine ⟨fun a => e.symm (a,L (f z)),?_,?_⟩
  · exact ha.comp (f := fun a => (a,L (f z))) (analyticAt_id.prod analyticAt_const)
  · filter_upwards [e.eventually_left_inverse hu] with q hq heq
    rw [← heq]
    exact hq

private theorem analytic_along_slice {e : PartialHomeomorph PlanePair PlanePair}
    {z : PlanePair} (hz : z ∈ e.source) (ha : AnalyticAt ℂ (e : PlanePair → PlanePair) z)
    {L T : PlanePair →L[ℂ] ℂ} {v : PlanePair}
    (hL : L (fderiv ℂ e z (0,1)) ≠ 0) (hv : L v = 0) (ht : T v ≠ 0) :
    ∃ u : PlanePair, fderiv ℂ e z u = v := by
  obtain ⟨r,hr,hr'⟩ := slice_parameter ha hL
  let l : ℂ → PlanePair := fun t => e z + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add (e z))
  have h0 : l 0 = e z := by simp [l]
  let β := e.symm ∘ l
  have hb : β 0 = z := by rw [show β 0 = e.symm (l 0) from rfl,h0,e.left_inv hz]
  have hlc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hmt : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ e.target :=
    hlc.continuousAt.eventually (e.open_target.eventually_mem (by rw [h0]; exact e.map_source hz))
  have hbc : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt β t :=
    hmt.mono fun _ h => (e.continuousAt_symm h).comp hlc.continuousAt
  have htβ := hbc.self_of_nhds.tendsto
  rw [hb] at htβ
  let α := Prod.fst ∘ β
  have hrβ : r ∘ α =ᶠ[𝓝 (0 : ℂ)] β := by
    filter_upwards [htβ.eventually hr',hmt] with t h h'
    apply h
    rw [show β t = e.symm (l t) from rfl,e.right_inv h']
    simp [l,hv]
  have hα : α 0 = z.1 := congrArg Prod.fst hb
  have hrα : AnalyticAt ℂ r (α 0) := by rwa [hα]
  have hr0 : r (α 0) = z := hrβ.self_of_nhds.trans hb
  let g := T ∘ (e ∘ r)
  have hg : AnalyticAt ℂ g (α 0) :=
    (T.analyticAt _).comp (AnalyticAt.comp (g := (e : PlanePair → PlanePair))
      (by rwa [hr0]) hrα)
  have heq : g ∘ α =ᶠ[𝓝 (0 : ℂ)] T ∘ l := by
    filter_upwards [hrβ,hmt] with t h h'
    change T (e ((r ∘ α) t)) = T (l t)
    rw [h,show β t = e.symm (l t) from rfl,e.right_inv h']
  have hga : AnalyticAt ℂ (g ∘ α) 0 := by
    have hal : AnalyticAt ℂ l 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact ((T.analyticAt _).comp hal).congr heq.symm
  have hn : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g (α t) = g (α 0) := by
    intro hh
    have hc : HasDerivAt (T ∘ l) 0 0 :=
      (hasDerivAt_const _ (g (α 0))).congr_of_eventuallyEq (heq.symm.trans hh)
    exact ht ((T.hasFDerivAt.comp_hasDerivAt _ hl).unique hc)
  have hαa := reparam_analytic (hbc.mono (fun _ h => h.fst)) hg hga hn
  have hβa : AnalyticAt ℂ β 0 := (hrα.comp hαa).congr hrβ
  have hd : HasFDerivAt e (fderiv ℂ e z) (β 0) := by
    rw [hb]
    exact ha.differentiableAt.hasFDerivAt
  refine ⟨deriv β 0,(hd.comp_hasDerivAt _ hβa.differentiableAt.hasDerivAt).unique ?_⟩
  exact hl.congr_of_eventuallyEq (hmt.mono fun _ h => e.right_inv h)

/-- A local homeomorphism in two complex coordinates with an analytic
forward map and a nonzero vertical derivative has an analytic inverse. -/
theorem analytic_inverse_of_vertical {e : PartialHomeomorph PlanePair PlanePair}
    {z : PlanePair} (hz : z ∈ e.source) (ha : AnalyticAt ℂ (e : PlanePair → PlanePair) z)
    (hw : fderiv ℂ e z (0,1) ≠ 0) :
    AnalyticAt ℂ (e.symm : PlanePair → PlanePair) (e z) := by
  let D := fderiv ℂ e z
  obtain ⟨L,T,v,hL,hv,ht⟩ := select_projection hw
  obtain ⟨u,hu⟩ := analytic_along_slice hz ha hL hv ht
  have hk (q : PlanePair) (hq : D q = 0) : q = 0 := by
    by_cases hq₁ : q.1 = 0
    · have he : q = q.2 • ((0,1) : PlanePair) := by ext <;> simp [hq₁]
      rw [he,map_smul] at hq
      rw [he,(smul_eq_zero.mp hq).resolve_right hw,zero_smul]
    · let a := u.1 / q.1
      let b := u.2 - a * q.2
      have he : u = a • q + b • ((0,1) : PlanePair) := by
        ext <;> simp [a,b,div_mul_cancel₀ _ hq₁]
      change D u = v at hu
      rw [he,map_add,map_smul,hq,smul_zero,zero_add,map_smul] at hu
      rw [← hu,map_smul] at hv
      rw [(smul_eq_zero.mp hv).resolve_right hL,zero_smul] at hu
      exact (ht (by rw [← hu,map_zero])).elim
  obtain ⟨G,hG⟩ := plane_equiv D hk
  exact e.analyticAt_symm' hz ha hG

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {x : P} {i : I}

/-- Both holomorphic directions of a regular projective flow box. -/
theorem Presents.forward_box_analytic (h : Presents F B) (hi : x ∈ (B.e i).source)
    {j : Fin 3} (hj : x ∈ (chart j).source) :
    AnalyticAt ℂ (B.e i ∘ (chart j).symm) (chart j x) := by
  let e := (B.e i).symm.trans (chart j)
  let z := B.e i x
  have hz : z ∈ (B.e i).target := (B.e i).map_source hi
  have hj' : (B.e i).symm z ∈ (chart j).source := by
    rwa [(B.e i).left_inv hi]
  have hn : fderiv ℂ e z (0,1) ≠ 0 := by
    intro hn
    exact one_ne_zero (h.box_ker_snd hz hj' (0,1) hn)
  have ha : AnalyticAt ℂ (e.symm : PlanePair → PlanePair) (e z) :=
    analytic_inverse_of_vertical (e := e) ⟨hz,hj'⟩ (h.box_analytic hz hj') hn
  have he : e z = chart j x := congrArg (chart j) ((B.e i).left_inv hi)
  rw [he] at ha
  exact ha

theorem Presents.smooth_box (h : Presents F B) (hi : x ∈ (B.e i).source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (B.e i) x := by
  have ha := h.forward_box_analytic hi (chart_cover x).choose_spec
  have hd : ContDiffAt ℝ ∞ (B.e i ∘ (chart (chart_cover x).choose).symm)
      (chart (chart_cover x).choose x) := ha.contDiffAt.restrict_scalars ℝ
  exact contMDiffAt_iff_source.mpr hd.contMDiffAt.contMDiffWithinAt

theorem Presents.smooth_transverse (h : Presents F B) (hi : x ∈ (B.e i).source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (B.t i) x :=
  (contDiffAt_snd (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp x (h.smooth_box hi)

theorem Presents.smooth_pull (h : Presents F B) (hi : x ∈ (B.e i).source)
    {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f (B.t i x)) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (fun y => f (B.t i y)) x :=
  hf.contMDiffAt.comp x (h.smooth_transverse hi)

theorem Presents.weight_pull_box (h : Presents F B) (hi : x ∈ (B.e i).source)
    {f : P → ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => f ((B.e i).symm z)) (B.e i x) := by
  let j := (chart_cover x).choose
  have hj : x ∈ (chart j).source := (chart_cover x).choose_spec
  have hd := contMDiffAt_iff_source.mp hf
  rw [modelWithCornersSelf_coe,range_id,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at hd
  have hg : ContDiffAt ℝ ∞ (f ∘ (chart j).symm) ((chart j ∘ (B.e i).symm) (B.e i x)) := by
    rw [Function.comp_apply,(B.e i).left_inv hi]
    exact hd
  have ha : ContDiffAt ℝ ∞ (chart j ∘ (B.e i).symm) (B.e i x) :=
    (h.hol.affine i hi j hj).contDiffAt.restrict_scalars ℝ
  apply (hg.comp _ ha).congr_of_eventuallyEq
  have he := ((B.e i).continuousAt_symm ((B.e i).map_source hi)).tendsto
  rw [(B.e i).left_inv hi] at he
  filter_upwards [he.eventually ((chart j).open_source.eventually_mem hj)] with z hz
  exact congrArg f ((chart j).left_inv hz).symm

theorem Presents.weight_smooth (h : Presents F B) (hi : x ∈ (B.e i).source)
    {f : P → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f) :
    ContDiffAt ℝ 1 (fun z => f ((B.e i).symm z)) (B.e i x) :=
  (h.weight_pull_box hi (hf x)).of_le (by simp)

end Levi.CP2
