import Levi.PencilDefining
import Levi.BoxSmooth

/-!
# Restriction of a regular analytic equation to a transversal

The inverse flow box pulls the given equation back to a regular real
analytic function. Saturation makes its zero set constant on plaques.
Along the central plaque its differential therefore vanishes in the
leaf direction, so the restriction to a transverse line is regular.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

variable {M : Set P} {p : P} {j : Fin 3}
    {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {i : I}

private theorem plaque_membership (hM : B.atlas.RegularCompact M)
    {z w : ℂ × ℂ} (hz : z ∈ (B.e i).target) (hw : w ∈ (B.e i).target) (he : z.2 = w.2) :
    (B.e i).symm z ∈ M ↔ (B.e i).symm w ∈ M := by
  have h : B.atlas.step ((B.e i).symm z) ((B.e i).symm w) := by
    refine ⟨i,(B.e i).map_target hz,(B.e i).map_target hw,?_⟩
    change (B.e i ((B.e i).symm z)).2 = (B.e i ((B.e i).symm w)).2
    rwa [(B.e i).right_inv hz,(B.e i).right_inv hw]
  exact ⟨fun h' => hM.saturated h' (B.atlas.step_leaf h),
    fun h' => hM.saturated h' (B.atlas.step_leaf (B.atlas.step_symm h))⟩

/-- A defining function that vanishes on a plaque has nonzero
differential on a transverse line through any regular point. -/
private theorem vertical_regular {a : ℂ × ℂ} {f : ℂ × ℂ → ℝ}
    (ha : AnalyticAt ℝ f a) (hn : fderiv ℝ f a ≠ 0)
    (hz : ∀ᶠ z in 𝓝 a.1, f (z,a.2) = 0) :
    fderiv ℝ (fun t => f (a.1,t)) a.2 ≠ 0 := by
  intro h
  have hd := ha.differentiableAt.hasFDerivAt
  have he : (fun z => f (z,a.2)) =ᶠ[𝓝 a.1] fun _ => 0 := hz
  have h₁ := (hd.comp a.1 ((hasFDerivAt_id (𝕜 := ℝ) a.1).prodMk
    (hasFDerivAt_const a.2 a.1))).fderiv.symm.trans
      ((he.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply _))
  have h₂ := (hd.comp a.2 ((hasFDerivAt_const (𝕜 := ℝ) a.1 a.2).prodMk
    (hasFDerivAt_id a.2))).fderiv.symm.trans h
  apply hn
  apply ContinuousLinearMap.ext
  intro y
  have hy₁ : fderiv ℝ f a (y.1,0) = 0 := DFunLike.congr_fun h₁ y.1
  have hy₂ : fderiv ℝ f a (0,y.2) = 0 := DFunLike.congr_fun h₂ y.2
  change fderiv ℝ f a y = 0
  rw [← show (y.1,0) + (0,y.2) = y by simp,map_add,hy₁,hy₂,zero_add]

private theorem transverse_submersion {A E : ℂ × ℂ → ℂ × ℂ} {x a : ℂ × ℂ}
    (ha : AnalyticAt ℂ A x) (he : AnalyticAt ℂ E a) (hx : E a = x)
    (hi : A ∘ E =ᶠ[𝓝 a] id) : fderiv ℂ (Prod.snd ∘ A) x ≠ 0 := by
  let g := Prod.snd ∘ A
  have hg : AnalyticAt ℂ g (E a) := by rw [hx]; exact analyticAt_snd.comp ha
  have hh : g ∘ E =ᶠ[𝓝 a] Prod.snd := hi.mono fun _ h => congrArg Prod.snd h
  have hd := hh.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hg.differentiableAt he.differentiableAt,hx,fderiv_snd] at hd
  intro hn
  change fderiv ℂ g x = 0 at hn
  rw [hn] at hd
  exact zero_ne_one (DFunLike.congr_fun hd ((0,1) : ℂ × ℂ))

/-- Holomorphic flow coordinates and a real analytic equation in the
transverse coordinate only. The differential of each factor is nonzero. -/
theorem AnalyticHypersurface.transversal (h : AnalyticHypersurface M)
    (hB : Presents F B) (hM : B.atlas.RegularCompact M) (hp : p ∈ M) :
    ∃ j, p ∈ (chart j).source ∧ ∃ g : ℂ × ℂ → ℂ, ∃ r : ℂ → ℝ,
      AnalyticAt ℂ g (chart j p) ∧ fderiv ℂ g (chart j p) ≠ 0 ∧
      AnalyticAt ℝ r (g (chart j p)) ∧ r (g (chart j p)) = 0 ∧
      fderiv ℝ r (g (chart j p)) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (chart j p), (chart j).symm y ∈ M ↔ r (g y) = 0 := by
  obtain ⟨j,hj,f,hf,hn,hz⟩ := h.defining p hp
  obtain ⟨i,hi⟩ := hM.regular hp
  change p ∈ (B.e i).source at hi
  let a := B.e i p
  let x := chart j p
  let A := B.e i ∘ (chart j).symm
  let E := chart j ∘ (B.e i).symm
  have ha : AnalyticAt ℂ A x := hB.forward_box_analytic hi hj
  have he : AnalyticAt ℂ E a := hB.hol.affine i hi j hj
  have hex : E a = x := congrArg (chart j) ((B.e i).left_inv hi)
  have hax : A x = a := congrArg (B.e i) ((chart j).left_inv hj)
  have ht : a ∈ (B.e i).target := (B.e i).map_source hi
  have hi' : ∀ᶠ y in 𝓝 x, (chart j).symm y ∈ (B.e i).source :=
    ((chart j).continuousAt_symm (by trivial : x ∈ (chart j).target)).preimage_mem_nhds
      ((B.e i).open_source.mem_nhds (by simpa [x,(chart j).left_inv hj] using hi))
  have hj' : ∀ᶠ z in 𝓝 a, (B.e i).symm z ∈ (chart j).source :=
    ((B.e i).continuousAt_symm ht).preimage_mem_nhds
      ((chart j).open_source.mem_nhds (by simpa [a,(B.e i).left_inv hi] using hj))
  have h₁ : A ∘ E =ᶠ[𝓝 a] id := by
    filter_upwards [hj',(B.e i).open_target.eventually_mem ht] with z hz' h'
    simp [A,E,(chart j).left_inv hz',(B.e i).right_inv h']
  have h₂ : E ∘ A =ᶠ[𝓝 x] id := by
    filter_upwards [hi'] with y hy
    simp [A,E,(B.e i).left_inv hy,(chart j).right_inv (show y ∈ (chart j).target by trivial)]
  let H := f ∘ E
  have hh : AnalyticAt ℝ H a :=
    (show AnalyticAt ℝ f (E a) by rwa [hex]).comp (he.restrictScalars (𝕜 := ℝ))
  have hh' : fderiv ℝ H a ≠ 0 := by
    have heq : H ∘ A =ᶠ[𝓝 x] f := h₂.mono fun _ h => congrArg f h
    have hd := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (show DifferentiableAt ℝ H (A x) by rw [hax]; exact hh.differentiableAt)
      (ha.restrictScalars (𝕜 := ℝ)).differentiableAt,hax] at hd
    intro hn'
    rw [hn'] at hd
    exact hn hd.symm
  have hz' : ∀ᶠ z in 𝓝 a, (B.e i).symm z ∈ M ↔ H z = 0 := by
    have hh₀ := he.continuousAt.eventually (show ∀ᶠ y in 𝓝 (E a),
      (chart j).symm y ∈ M ↔ f y = 0 by rwa [hex])
    filter_upwards [hh₀,hj'] with z hz'' hj''
    simpa only [H,E,Function.comp_apply,(chart j).left_inv hj''] using hz''
  have hm : (B.e i).symm a ∈ M := by simpa [a,(B.e i).left_inv hi] using hp
  have hlo : ∀ᶠ w in 𝓝 a.1, H (w,a.2) = 0 := by
    have hl : ContinuousAt (fun w => (w,a.2)) a.1 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hl.eventually (hz'.and ((B.e i).open_target.eventually_mem ht))] with w hw
    exact hw.1.mp ((plaque_membership hM hw.2 ht rfl).mpr hm)
  let g := Prod.snd ∘ A
  let r := fun t => H (a.1,t)
  have hg : AnalyticAt ℂ g x := analyticAt_snd.comp ha
  have hga : g x = a.2 := congrArg Prod.snd hax
  have hR : AnalyticAt ℝ r a.2 := hh.comp (f := fun t => (a.1,t))
    (analyticAt_const.prod analyticAt_id)
  refine ⟨j,hj,g,r,hg,transverse_submersion ha he hex h₁,?_,?_,?_,?_⟩
  · change AnalyticAt ℝ r (g x)
    rwa [hga]
  · change r (g x) = 0
    rw [hga]
    exact hz'.self_of_nhds.mp hm
  · change fderiv ℝ r (g x) ≠ 0
    rw [hga]
    exact vertical_regular hh hh' hlo
  · have hc : Tendsto (fun y => (a.1,g y)) (𝓝 x) (𝓝 a) := by
      simpa only [hga] using (tendsto_const_nhds (x := a.1)).prodMk_nhds hg.continuousAt.tendsto
    filter_upwards [hi',hc.eventually (hz'.and ((B.e i).open_target.eventually_mem ht))]
      with y hy hy'
    have hstep := plaque_membership hM ((B.e i).map_source hy) hy'.2
      (show (B.e i ((chart j).symm y)).2 = g y from rfl)
    rw [(B.e i).left_inv hy] at hstep
    exact hstep.trans hy'.1

end Levi.ConePencil
