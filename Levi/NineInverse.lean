import Levi.NineDefs
import Levi.AdaptedGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth recovery of graph parameters near all centers

A graph view is only accompanied by its inclusions as germs. Recovering the
transverse real parameter by a local inverse gives a *single* smooth function
on an ambient neighborhood. Its graph identity persists at nearby centers.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets
open scoped ContDiff

namespace Nine


private def readPair (l : ℂ →L[ℝ] ℝ) (y : D₂) : X := (y.1,l y.2)

private def withHeight (f : X → ℂ) (q : X) : D₂ := (q.1,f q)

private theorem invAt {g : X → X} {q : X}
    (hd : DifferentiableAt ℝ g q) (h : ∀ v, (fderiv ℝ g q v).1 = v.1)
    (hne : (fderiv ℝ g q (0,1)).2 ≠ 0) :
    ∃ D : X ≃L[ℝ] X, HasFDerivAt g (D : X →L[ℝ] X) q := by
  let L := fderiv ℝ g q
  have hzero (u : X) (hu : L u = 0) : u = 0 := by
    obtain ⟨z,t⟩ := u
    have hz : z = 0 := (h (z,t)).symm.trans (congrArg Prod.fst hu)
    subst z
    have ht : (t • L (0,1)).2 = 0 := by
      rw [← map_smul,show t • ((0,1) : X) = (0,t) by simp,hu]
      rfl
    change t * (L (0,1)).2 = 0 at ht
    exact Prod.ext rfl ((mul_eq_zero.mp ht).resolve_right hne)
  have hi : Function.Injective L.toLinearMap := by
    intro u v huv
    apply sub_eq_zero.mp
    exact hzero _ (by rw [map_sub]; exact sub_eq_zero.mpr huv)
  let e := LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩
  exact ⟨e.toContinuousLinearEquiv,hd.hasFDerivAt⟩

private theorem reader {f : X → ℂ} {a b : ℝ} (F : Graph f a b) :
    ∃ s : D₂ → ℝ, (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ s y) ∧
      ∀ᶠ q : X in 𝓝 0, s (q.1, f q) = q.2 := by
  let d := deriv (fun t : ℝ => f (0,t)) 0
  have hn : d ≠ 0 := F.regular 0 (mem_ball_self F.ha) 0 (mem_ball_self F.hb)
  let l := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ d⁻¹)
  have hl : l d = 1 := by
    change (d⁻¹ * d).re = 1
    rw [inv_mul_cancel₀ hn,Complex.one_re]
  let g := readPair l ∘ withHeight f
  have hread : ContDiff ℝ ∞ (readPair l) :=
    contDiff_fst.prodMk (l.contDiff.comp contDiff_snd)
  have ho : IsOpen (graphBox a b) := isOpen_ball.prod isOpen_ball
  have h₀ : (0 : X) ∈ graphBox a b := ⟨mem_ball_self F.ha,mem_ball_self F.hb⟩
  have hs : ∀ᶠ q in 𝓝 (0 : X), ContDiffAt ℝ ∞ g q := by
    filter_upwards [ho.mem_nhds h₀] with q hq
    exact hread.contDiffAt.comp q (contDiffAt_fst.prodMk (F.smooth.contDiffAt (ho.mem_nhds hq)))
  have hz : (fderiv ℝ g 0 (0,1)).2 = 1 := by
    let r : ℝ → X := fun t => (0,t)
    have hr : HasDerivAt r ((0,1) : X) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hgr := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hr
    have hfr : HasDerivAt (f ∘ r) d 0 := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
    have hgr' : HasDerivAt (g ∘ r) ((0,l d) : X) 0 :=
      (hasDerivAt_const _ _).prodMk (l.hasFDerivAt.comp_hasDerivAt _ hfr)
    exact (congrArg Prod.snd (hgr.unique hgr')).trans hl
  have hc : ContinuousAt (fun q : X => (fderiv ℝ g q (0,1)).2) 0 :=
    ((hs.self_of_nhds.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt.snd
  have hD : ∀ᶠ q in 𝓝 (0 : X),
      ∃ D : X ≃L[ℝ] X, HasFDerivAt g (D : X →L[ℝ] X) q := by
    filter_upwards [hs,hc.eventually_ne (hz.trans_ne one_ne_zero)] with q hq hne
    have hd := hq.differentiableAt (by simp)
    apply invAt hd _ hne
    intro v
    exact DFunLike.congr_fun (hd.hasFDerivAt.fst.unique hasFDerivAt_fst) v
  obtain ⟨D,hD₀⟩ := hD.self_of_nhds
  let e := hs.self_of_nhds.toPartialHomeomorph g hD₀ (by simp)
  have hm : (0 : X) ∈ e.source :=
    hs.self_of_nhds.mem_toPartialHomeomorph_source hD₀ (by simp)
  have hg : g 0 = 0 := by
    have hf : f 0 = 0 := F.central 0 (mem_ball_self F.ha)
    exact Prod.ext rfl (show l (f 0) = 0 by rw [hf,map_zero])
  have ht : (0 : X) ∈ e.target := hg ▸ (show g 0 ∈ e.target from e.map_source hm)
  have he : e.symm 0 = 0 := by
    have he : e.symm (g 0) = 0 := e.left_inv hm
    rwa [hg] at he
  have hinv : ∀ᶠ x in 𝓝 (0 : X), ContDiffAt ℝ ∞ e.symm x := by
    have ht' : Tendsto e.symm (𝓝 0) (𝓝 0) := by
      simpa only [he] using (e.continuousAt_symm ht).tendsto
    filter_upwards [e.open_target.mem_nhds ht,ht'.eventually hs,ht'.eventually hD]
      with x hx hx' ⟨D',hD'⟩
    exact e.contDiffAt_symm hx hD' hx'
  have ht' : Tendsto (readPair l) (𝓝 0) (𝓝 0) := by
    have hr₀ : readPair l 0 = 0 := Prod.ext rfl (map_zero l)
    simpa only [hr₀] using hread.continuous.tendsto 0
  refine ⟨Prod.snd ∘ e.symm ∘ readPair l,?_,?_⟩
  · filter_upwards [ht'.eventually hinv] with y hy
    exact (hy.comp y hread.contDiffAt).snd
  · filter_upwards [e.open_source.mem_nhds hm] with q hq
    exact congrArg Prod.snd (e.left_inv hq)

variable {K : Set P} {x : P} (A : GraphView K x)

/-- The same parameter function works for a whole neighborhood of graph
points. In particular we may differentiate on both sides of a change of
chart before specializing to the center. -/
theorem recover_near (hc : A.Covers) :
    ∃ s : D₂ → ℝ, ∀ᶠ q in 𝓝 (0 : X), q ∈ graphBox A.a A.b ∧
      pt A q ∈ A.e.target ∧ loc A q ∈ K ∧ s (pt A q) = q.2 ∧
      (∀ᶠ u in 𝓝 (pt A q), ContDiffAt ℝ ∞ s u) ∧
      ∀ᶠ u in 𝓝 (pt A q), A.e.symm u ∈ K → A.f (u.1, s u) = u.2 := by
  obtain ⟨s,hs,he⟩ := reader A.graph
  obtain ⟨r,hr,he'⟩ := Metric.eventually_nhds_iff.mp he
  have ho : IsOpen (graphBox A.a A.b) := isOpen_ball.prod isOpen_ball
  have h₀ : (0 : X) ∈ graphBox A.a A.b :=
    ⟨mem_ball_self A.graph.ha,mem_ball_self A.graph.hb⟩
  have hp : Tendsto (pt A) (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt (pt A) 0 :=
      continuousAt_fst.prodMk (A.graph.smooth.continuousOn.continuousAt (ho.mem_nhds h₀))
    have hp₀ : pt A 0 = 0 := Prod.ext rfl (A.graph.central 0 (mem_ball_self A.graph.ha))
    simpa only [hp₀] using ht.tendsto
  have htar : ∀ᶠ u in 𝓝 (0 : D₂), u ∈ A.e.target := A.e.open_target.mem_nhds A.target
  have hr' : ∀ᶠ u in 𝓝 (0 : D₂), A.e.symm u ∈ K → A.f (u.1, s u) = u.2 := by
    filter_upwards [htar,A.tends.eventually (hc r hr)] with u hu hk
    intro hK
    obtain ⟨z,hz,t,ht,heq⟩ := hk hK
    rw [A.e.right_inv hu] at heq
    have hst : s (z,A.f (z,t)) = t :=
      he' (by rw [Prod.dist_eq]; exact max_lt hz ht : dist (z,t) (0 : X) < r)
    rw [heq,hst]
  refine ⟨s,?_⟩
  filter_upwards [ho.mem_nhds h₀,hp.eventually htar,A.inside,he,hp.eventually hs.eventually_nhds,
    hp.eventually hr'.eventually_nhds] with q hq ht hk hs₁ hs₂ hs₃
  exact ⟨hq,ht,hk,hs₁,hs₂,hs₃⟩

theorem good_near (hc : A.Covers) : ∀ᶠ q in 𝓝 (0 : X), good A q := by
  obtain ⟨s,hs⟩ := recover_near A hc
  filter_upwards [hs] with q ⟨hq,ht,hk,he,hd,hr⟩
  exact ⟨hq,ht,hk,s,he,hd.self_of_nhds.differentiableAt (by simp),hr⟩

end Nine
end Levi.CP2
