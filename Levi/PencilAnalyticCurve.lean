import Levi.PencilCurveExtension
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Holomorphic straightening of a real analytic plane curve

Complete the normal differential to real analytic coordinates. Restricting
the inverse map to the first axis parametrizes the zero locus. The
holomorphic extension of this parametrization has nonzero derivative,
and its inverse straightens the original germ.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex

variable {p : ℂ} {r : ℂ → ℝ}

private theorem curve_complement {L : ℂ →L[ℝ] ℝ} (hn : L ≠ 0) :
    ∃ l : ℂ →L[ℝ] ℝ, ∀ v : ℂ, l v = 0 → L v = 0 → v = 0 := by
  have he (v : ℂ) : v = v.re • (1 : ℂ) + v.im • I := by
    simpa only [real_smul,mul_one] using v.re_add_im.symm
  by_cases h₁ : L 1 = 0
  · have hI : L I ≠ 0 := by
      intro hI
      apply hn
      ext v
      rw [he v,map_add,map_smul,map_smul,h₁,hI]
      simp
    refine ⟨reCLM,?_⟩
    intro v hv hl
    change v.re = 0 at hv
    rw [he v,hv,zero_smul,zero_add,map_smul,smul_eq_mul] at hl
    rw [he v,hv,(mul_eq_zero.mp hl).resolve_right hI,zero_smul,zero_smul,add_zero]
  · refine ⟨imCLM,?_⟩
    intro v hv hl
    change v.im = 0 at hv
    rw [he v,hv,zero_smul,add_zero,map_smul,smul_eq_mul] at hl
    rw [he v,hv,(mul_eq_zero.mp hl).resolve_right h₁,zero_smul,zero_smul,add_zero]

private theorem curve_parameter (hr : AnalyticAt ℝ r p) (h0 : r p = 0)
    (hn : fderiv ℝ r p ≠ 0) :
    ∃ (l : ℂ → ℝ) (f : ℝ → ℂ), AnalyticAt ℝ l p ∧ l p = 0 ∧
      AnalyticAt ℝ f 0 ∧ f 0 = p ∧ (∀ᶠ t in 𝓝 (0:ℝ), l (f t) = t ∧ r (f t) = 0) ∧
      (∀ᶠ z in 𝓝 p, r z = 0 → f (l z) = z) := by
  obtain ⟨L,hL⟩ := curve_complement hn
  let l (z : ℂ) := L z - L p
  let E (z : ℂ) := (l z,r z)
  have hl : AnalyticAt ℝ l p := (L.analyticAt p).sub analyticAt_const
  have hE : AnalyticAt ℝ E p := hl.prod hr
  have h₀ : E p = 0 := Prod.ext (sub_self _) h0
  have hker (v : ℂ) (hv : fderiv ℝ E p v = 0) : v = 0 := by
    have hd : HasFDerivAt E _ p :=
      (L.hasFDerivAt.sub_const (L p)).prodMk hr.differentiableAt.hasFDerivAt
    rw [hd.fderiv] at hv
    exact hL v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hi : Function.Injective (fderiv ℝ E p).toLinearMap := by
    intro x y h
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr h))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    equivRealProdCLM.toLinearEquiv.finrank_eq).mp hi
  let D := (LinearEquiv.ofBijective (fderiv ℝ E p).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt E (D : ℂ →L[ℝ] ℝ × ℝ) p := hE.hasStrictFDerivAt
  let e := hD.toPartialHomeomorph E
  have hp : p ∈ e.source := hD.mem_toPartialHomeomorph_source
  have he : e p = 0 := h₀
  have ha : AnalyticAt ℝ (⇑e.symm) (0,0) := by
    rw [show ((0,0) : ℝ × ℝ) = e p from he.symm]
    exact e.analyticAt_symm' (i := D) hp hE rfl
  let f (t : ℝ) := e.symm (t,0)
  have hf : AnalyticAt ℝ f 0 := ha.comp (f := fun t => (t,0)) (analyticAt_id.prod analyticAt_const)
  have hf₀ : f 0 = p := by
    change e.symm 0 = p
    rw [← he,e.left_inv hp]
  refine ⟨l,f,hl,sub_self _,hf,hf₀,?_,?_⟩
  · have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (e.eventually_right_inverse (he ▸ e.map_source hp))] with t ht
    exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  · filter_upwards [e.eventually_left_inverse hp] with z hz h
    change e.symm (l z,r z) = z at hz
    rw [h] at hz
    exact hz


/-- The germ of a regular zero set of a real analytic function on the
complex plane is the real locus of a local holomorphic coordinate. -/
theorem straighten_real_curve (hr : AnalyticAt ℝ r p) (h0 : r p = 0)
    (hn : fderiv ℝ r p ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ deriv g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, r z = 0 ↔ (g z).im = 0 := by
  obtain ⟨l,f,hl,hl₀,hf,hf₀,hfr,hfl⟩ := curve_parameter hr h0 hn
  obtain ⟨F,hF,hFe⟩ := real_curve_extension hf
  have hF₀ : F 0 = p := by simpa only [ofReal_zero,hf₀] using hFe.self_of_nhds
  have hF' : deriv F 0 ≠ 0 := by
    have he : (fun t : ℝ => l (F t)) =ᶠ[𝓝 0] id := by
      filter_upwards [hFe,hfr] with t ht ht'
      rw [ht,ht'.1]
      rfl
    have hd : HasDerivAt F (deriv F 0) ((0:ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact hF.differentiableAt.hasDerivAt
    have hl' : AnalyticAt ℝ l (F ((0:ℝ) : ℂ)) := by rw [ofReal_zero,hF₀]; exact hl
    have hder := (hl'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd.comp_ofReal).deriv
    intro h
    rw [h,map_zero] at hder
    exact one_ne_zero ((deriv_id (0:ℝ)).symm.trans (he.deriv_eq.symm.trans hder))
  have hs : HasStrictDerivAt F (deriv F 0) 0 := hF.hasStrictFDerivAt.hasStrictDerivAt
  have hi := hs.hasStrictFDerivAt_equiv hF'
  let g := hs.localInverse F (deriv F 0) 0 hF'
  have hg : AnalyticAt ℂ g (F 0) :=
    (hi.toPartialHomeomorph F).analyticAt_symm' hi.mem_toPartialHomeomorph_source
      hF hi.hasFDerivAt.fderiv
  have hg₀ : g (F 0) = 0 := hi.localInverse_apply_image
  have hg' : deriv g (F 0) ≠ 0 :=
    (hs.to_localInverse hF').hasDerivAt.deriv.trans_ne (inv_ne_zero hF')
  have h₁ : ∀ᶠ y in 𝓝 (0:ℂ), g (F y) = y := hi.eventually_left_inverse
  have h₂ : ∀ᶠ z in 𝓝 (F 0), F (g z) = z := hi.eventually_right_inverse
  rw [hF₀] at hg hg₀ hg' h₂
  have ht : Tendsto l (𝓝 p) (𝓝 0) := hl₀ ▸ hl.continuousAt.tendsto
  have hu : Tendsto (fun z => (g z).re) (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply,hg₀,zero_re] using
      (continuous_re.continuousAt.comp hg.continuousAt).tendsto
  have hv : Tendsto (fun z => (l z : ℂ)) (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply,ofReal_zero] using (continuous_ofReal.tendsto 0).comp ht
  refine ⟨g,hg,hg',?_⟩
  filter_upwards [ht.eventually hFe,hfl,hv.eventually h₁,hu.eventually hFe,
    hu.eventually hfr,h₂] with z he hl' h₁' hf' hr' h₂'
  constructor
  · intro hz
    rw [he,hl' hz] at h₁'
    rw [h₁',ofReal_im]
  · intro hz
    have he' : ((g z).re : ℂ) = g z := Complex.ext rfl hz.symm
    rw [he',h₂'] at hf'
    rw [hf']
    exact hr'.2

end Levi.ConePencil
