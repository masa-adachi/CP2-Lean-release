import Levi.PencilAnalyticCurve
import Levi.PencilSurfaceExtension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# A totally real analytic surface in a regular real hypersurface

A rank-one correction to translation straightens the defining function
while fixing the derivative of the chart. Each complex coordinate axis
meets the tangent hyperplane in a nonzero real vector. Their span gives
a real analytic surface whose holomorphic extension has invertible
differential.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex

private abbrev Plane := ℂ × ℂ
private abbrev RealPlane := ℝ × ℝ

private theorem phase_kernel (l : ℂ →L[ℝ] ℝ) : ∃ a : ℂ, a ≠ 0 ∧ l a = 0 := by
  by_cases h : l 1 = 0
  · exact ⟨1,one_ne_zero,h⟩
  refine ⟨I - (l I / l 1) • (1 : ℂ),?_,?_⟩
  · intro hz
    have := congrArg Complex.im hz
    simp [real_smul] at this
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

private def axes (a b : ℂ) : RealPlane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)

private theorem surface_frame (l : Plane →L[ℝ] ℝ) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ t : RealPlane, l (axes a b t) = 0 := by
  obtain ⟨a,ha,ha'⟩ := phase_kernel (l.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  obtain ⟨b,hb,hb'⟩ := phase_kernel (l.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  change l (a,0) = 0 at ha'
  change l (0,b) = 0 at hb'
  refine ⟨a,b,ha,hb,fun t => ?_⟩
  have he : axes a b t = t.1 • ((a,0) : Plane) + t.2 • ((0,b) : Plane) := by
    ext <;> simp [axes]
  rw [he,map_add,map_smul,map_smul,ha',hb',smul_zero,smul_zero,add_zero]

private theorem surface_chart {r : Plane → ℝ} {p : Plane}
    (hr : AnalyticAt ℝ r p) (h0 : r p = 0) (hn : fderiv ℝ r p ≠ 0)
    (D : RealPlane →L[ℝ] Plane) (hD : ∀ t, fderiv ℝ r p (D t) = 0) :
    ∃ f : RealPlane → Plane, AnalyticAt ℝ f 0 ∧ f 0 = p ∧ fderiv ℝ f 0 = D ∧
      ∀ᶠ t in 𝓝 0, r (f t) = 0 := by
  let l := fderiv ℝ r p
  have hex : ∃ u, l u ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ := hex
  let n : Plane := (l u)⁻¹ • u
  have h₁ : l n = 1 := by
    unfold n
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  let E (v : Plane) := (v - p) + (r v - (l v - l p)) • n
  have hE : AnalyticAt ℝ E p :=
    (analyticAt_id.sub analyticAt_const).add
      ((hr.sub ((l.analyticAt p).sub analyticAt_const)).smul analyticAt_const)
  have he (v : Plane) : l (E v) = r v := by
    unfold E
    rw [map_add,map_sub,map_smul,h₁,smul_eq_mul,mul_one,add_sub_cancel]
  have h₀ : E p = 0 := by simp [E,h0]
  let A := ContinuousLinearEquiv.refl ℝ Plane
  have hd : fderiv ℝ E p = (A : Plane →L[ℝ] Plane) := by
    have h : HasFDerivAt E _ p :=
      ((hasFDerivAt_id p).sub_const p).add
        ((hr.differentiableAt.hasFDerivAt.sub (l.hasFDerivAt.sub_const (l p))).smul_const n)
    rw [h.fderiv]
    ext v <;> simp [l,A]
  have hs : HasStrictFDerivAt E (A : Plane →L[ℝ] Plane) p := hd ▸ hE.hasStrictFDerivAt
  let e := hs.toPartialHomeomorph E
  have hp : p ∈ e.source := hs.mem_toPartialHomeomorph_source
  have ha : AnalyticAt ℝ (⇑e.symm) 0 := by
    rw [← h₀]
    exact e.analyticAt_symm' (i := A) hp hE hd
  let f : RealPlane → Plane := e.symm ∘ D
  have hf : AnalyticAt ℝ f 0 :=
    (show AnalyticAt ℝ (⇑e.symm) (D 0) by rwa [map_zero]).comp (D.analyticAt 0)
  have hf₀ : f 0 = p := by
    rw [show f 0 = e.symm (D 0) from rfl,map_zero,← show e p = 0 from h₀,e.left_inv hp]
  have hlim : Tendsto D (𝓝 0) (𝓝 0) := by simpa using D.continuous.tendsto 0
  have hm : E ∘ f =ᶠ[𝓝 0] D :=
    hlim.eventually (e.eventually_right_inverse ((show e p = 0 from h₀) ▸ e.map_source hp))
  refine ⟨f,hf,hf₀,?_,?_⟩
  · have hv := hm.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (show DifferentiableAt ℝ E (f 0) by rw [hf₀]; exact hE.differentiableAt)
      hf.differentiableAt,hf₀,hd,D.hasFDerivAt.fderiv] at hv
    exact hv
  · filter_upwards [hm] with t ht
    rw [← he,show E (f t) = D t from ht]
    exact hD t


private def realInclusion : RealPlane →L[ℝ] Plane :=
  ofRealCLM.prodMap ofRealCLM

private theorem surface_extension {f : RealPlane → Plane} (hf : AnalyticAt ℝ f 0) :
    ∃ L : Plane → Plane, AnalyticAt ℂ L 0 ∧ L 0 = f 0 ∧ L ∘ realInclusion =ᶠ[𝓝 0] f := by
  obtain ⟨F,hF,h₁⟩ := real_surface_extension (f := fun t => (f t).1) (analyticAt_fst.comp hf)
  obtain ⟨G,hG,h₂⟩ := real_surface_extension (f := fun t => (f t).2) (analyticAt_snd.comp hf)
  let L (z : Plane) := (F z,G z)
  have he : L ∘ realInclusion =ᶠ[𝓝 0] f := by
    filter_upwards [h₁,h₂] with t ht ht'
    exact Prod.ext ht ht'
  have h₀ := he.eq_of_nhds
  rw [Function.comp_apply,map_zero] at h₀
  exact ⟨L,hF.prod hG,h₀,he⟩

private theorem derivative_on_frame {f : RealPlane → Plane} {L : Plane → Plane} {a b : ℂ}
    (hL : AnalyticAt ℂ L 0) (he : L ∘ realInclusion =ᶠ[𝓝 0] f)
    (hd : fderiv ℝ f 0 = axes a b) (v : Plane) :
    fderiv ℂ L 0 v = (v.1 * a,v.2 * b) := by
  have hD : HasFDerivAt L (fderiv ℂ L 0) (realInclusion 0) := by
    rw [map_zero]
    exact hL.differentiableAt.hasFDerivAt
  have hm := he.fderiv_eq (𝕜 := ℝ)
  rw [((hD.restrictScalars ℝ).comp 0 realInclusion.hasFDerivAt).fderiv,hd] at hm
  have h₁ : fderiv ℂ L 0 (1,0) = (a,0) := by
    have h := DFunLike.congr_fun hm ((1,0) : RealPlane)
    change fderiv ℂ L 0 (((1:ℝ):ℂ),((0:ℝ):ℂ)) = ((1:ℝ) • a,(0:ℝ) • b) at h
    simpa using h
  have h₂ : fderiv ℂ L 0 (0,1) = (0,b) := by
    have h := DFunLike.congr_fun hm ((0,1) : RealPlane)
    change fderiv ℂ L 0 (((0:ℝ):ℂ),((1:ℝ):ℂ)) = ((0:ℝ) • a,(1:ℝ) • b) at h
    simpa using h
  have hv : v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) = v := by simp
  calc
    _ = fderiv ℂ L 0 (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) := by rw [hv]
    _ = _ := by rw [map_add,map_smul,map_smul,h₁,h₂]; simp

/-- A regular real analytic hypersurface germ in two complex variables
contains a parametric real surface with locally invertible holomorphic
extension. In particular the origin is the only nearby preimage of p. -/
theorem real_surface_patch {r : ℂ × ℂ → ℝ} {p : ℂ × ℂ} (hr : AnalyticAt ℝ r p)
    (h0 : r p = 0) (hn : fderiv ℝ r p ≠ 0) :
    ∃ L : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ L 0 ∧ L 0 = p ∧
      (∀ᶠ t : ℝ × ℝ in 𝓝 0, r (L (t.1,t.2)) = 0) ∧
      ∀ᶠ q in 𝓝 (0:ℂ × ℂ), L q = p → q = 0 := by
  obtain ⟨a,b,ha,hb,hD⟩ := surface_frame (fderiv ℝ r p)
  obtain ⟨f,hf,h₀,hd,hm⟩ := surface_chart hr h0 hn (axes a b) hD
  obtain ⟨L,hL,hL₀,he⟩ := surface_extension hf
  have hp := hL₀.trans h₀
  refine ⟨L,hL,hp,?_,?_⟩
  · filter_upwards [he,hm] with t ht ht'
    change r ((L ∘ realInclusion) t) = 0
    rwa [ht]
  · have hi : Function.Injective (fderiv ℂ L 0).toLinearMap := by
      intro x y hx
      change fderiv ℂ L 0 x = fderiv ℂ L 0 y at hx
      rw [derivative_on_frame hL he hd,derivative_on_frame hL he hd] at hx
      exact Prod.ext (mul_right_cancel₀ ha (congrArg Prod.fst hx))
        (mul_right_cancel₀ hb (congrArg Prod.snd hx))
    let A := (LinearEquiv.ofBijective (fderiv ℂ L 0).toLinearMap
      ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt L (A : Plane →L[ℂ] Plane) 0 := hL.hasStrictFDerivAt
    let e := hs.toPartialHomeomorph L
    have hsrc : 0 ∈ e.source := hs.mem_toPartialHomeomorph_source
    filter_upwards [e.open_source.eventually_mem hsrc] with q hq h
    exact e.injOn hq hsrc (h.trans hp.symm)

end Levi.ConePencil
