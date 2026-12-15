import Levi.BundleDefs

/-!
# A smooth splitting in each flow box

An overlap is triangular, with a nonvanishing first derivative on the
leaf direction. Its shear is therefore holomorphic. The weighted shear
is smooth even at the deleted trace since the weights have support
strictly inside the corresponding boxes.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {i j : I} {x : P}

theorem change_info (_h : Presents F B) (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    let z := B.e i x
    let L := fderiv ℂ (change B j i) z
    AnalyticAt ℂ (change B j i) z ∧ (L (1,0)).2 = 0 ∧ (L (1,0)).1 ≠ 0 ∧
      AnalyticAt ℂ (shear B j i) z := by
  let z := B.e i x
  let L := fderiv ℂ (change B j i) z
  have ha : AnalyticAt ℂ (change B j i) z := B.hol i j x hi hj
  have hz : z ∈ (B.e i).target := (B.e i).map_source hi
  have hh : Tendsto (B.e i).symm (𝓝 z) (𝓝 x) := by
    simpa only [z,(B.e i).left_inv hi] using ((B.e i).continuousAt_symm hz).tendsto
  have hd : HasFDerivAt (change B j i) L z := ha.differentiableAt.hasFDerivAt
  have hv : (L (1,0)).2 = 0 := by
    obtain ⟨φ,hφ,he⟩ := B.firstIntegral i j x hi hj
    have heq : Prod.snd ∘ change B j i =ᶠ[𝓝 z] φ ∘ Prod.snd := by
      filter_upwards [hh.eventually he,(B.e i).open_target.eventually_mem hz] with y hy hy'
      simpa only [change,Function.comp_apply,(B.e i).right_inv hy'] using hy
    have hf : HasFDerivAt (φ ∘ Prod.snd)
        ((fderiv ℂ φ z.2).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
      hφ.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_snd)
    have hc : HasFDerivAt (Prod.snd ∘ change B j i) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp L) z :=
      hasFDerivAt_snd.comp z hd
    have e := hc.unique (hf.congr_of_eventuallyEq heq)
    change ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp L) (1,0) = 0
    rw [e]
    simp
  have hn : (L (1,0)).1 ≠ 0 := by
    have hzy : change B j i z = B.e j x := by simp only [change,z,Function.comp_apply,(B.e i).left_inv hi]
    have hb : AnalyticAt ℂ (change B i j) (change B j i z) := by
      rw [hzy]
      exact B.hol j i x hj hi
    have hid : change B i j ∘ change B j i =ᶠ[𝓝 z] id := by
      filter_upwards [hh.eventually ((B.e j).open_source.eventually_mem hj),
        (B.e i).open_target.eventually_mem hz] with y hy hy'
      simp only [change,Function.comp_apply,(B.e j).left_inv hy,(B.e i).right_inv hy',id]
    have he := (hb.differentiableAt.hasFDerivAt.comp z hd).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq hid)
    intro h0
    have he' := DFunLike.congr_fun he ((1,0) : PlanePair)
    have hh' : L (1,0) = 0 := Prod.ext h0 hv
    simp [hh'] at he'
    exact zero_ne_one (congrArg Prod.fst he')
  have hc (u : PlanePair) : AnalyticAt ℂ (fun y => (fderiv ℂ (change B j i) y u).1) z := by
    have hL : AnalyticAt ℂ (fun y => fderiv ℂ (change B j i) y u) z :=
      ((ContinuousLinearMap.apply ℂ PlanePair u).analyticAt _).comp
        (f := fderiv ℂ (change B j i)) ha.fderiv
    exact analyticAt_fst.comp hL
  exact ⟨ha,hv,hn,(hc (0,1)).div (hc (1,0)) hn⟩

theorem blend_smooth (h : Presents F B) {K : Set P} {n : ℕ} {r : Fin n → I} {χ : Fin n → P → ℝ}
    (A : BoxPartition B K r χ) (hi : x ∈ (B.e i).source) :
    ContDiffAt ℝ ∞ (blend B r χ i) (B.e i x) := by
  apply ContDiffAt.sum (f := fun l z => (χ l ((B.e i).symm z) : ℂ) * shear B (r l) i z)
  intro l _
  by_cases ht : x ∈ tsupport (χ l)
  · have ha := (change_info h hi (A.sub l ht)).2.2.2
    have hc := h.weight_pull_box hi (A.smooth l x)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hc).mul (ha.contDiffAt.restrict_scalars ℝ)
  · have hh := ((B.e i).continuousAt_symm ((B.e i).map_source hi)).tendsto
    rw [(B.e i).left_inv hi] at hh
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [hh.eventually (not_mem_tsupport_iff_eventuallyEq.mp ht)] with z hz
    simp [hz]

end Levi.CP2.Bundle
