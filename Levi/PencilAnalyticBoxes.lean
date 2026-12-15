import Levi.PencilAnalyticPatch
import Levi.PencilRealBoxes
import Levi.SmoothRealize
import Levi.StraightProjective

/-!
# Complexifying the tangent plaques of a flattened hypersurface

The central immersed disc in the definition of tangency has real first
coordinate in the flattening, hence constant first coordinate by the
open mapping theorem. Its derivative spans the plaque direction modulo
the radial line. The identity theorem in the transverse variable then
extends the tangency relation to a whole complex bidisc.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

variable {d : ℕ} {F : Form d} {M : Set P} {p : P} {a : ℂ × ℂ} {i : Fin 3}

private theorem real_constant {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ z in 𝓝 (0:ℂ), (f z).im = 0) : f =ᶠ[𝓝 0] fun _ => f 0 := by
  apply hf.eventually_constant_or_nhds_le_map_nhds.resolve_right
  intro h
  have hh : ∀ᶠ z in 𝓝 (f 0), z.im = 0 := h hr
  have ht : Tendsto (fun t : ℝ => f 0 + (t:ℂ)*Complex.I) (𝓝[≠] 0) (𝓝 (f 0)) := by
    simpa using (((Complex.continuous_ofReal.tendsto (0:ℝ)).mul_const Complex.I).const_add
      (f 0)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hh)).exists
  exact ht (by simpa [hr.self_of_nhds] using he)

theorem extend_transverse {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hr : ∀ᶠ a in 𝓝 (0:ℂ × ℂ), a.1.im = 0 → g a = 0) :
    ∀ᶠ a in 𝓝 (0:ℂ × ℂ), g a = 0 := by
  obtain ⟨r,hr',hs⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually_analyticAt.and hr)
  filter_upwards [ball_mem_nhds (0:ℂ × ℂ) hr'] with a ha
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : (z,a.2) ∈ ball (0:ℂ × ℂ) r := by
    rw [mem_ball,Prod.dist_eq]
    rw [mem_ball,Prod.dist_eq] at ha
    exact max_lt hz (max_lt_iff.mp ha).2
  have h : AnalyticOnNhd ℂ (fun z => g (z,a.2)) (ball (0:ℂ) r) :=
    fun z hz => (hs _ (hn z hz)).1.comp (f := fun w => (w,a.2))
      (analyticAt_id.prod analyticAt_const)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    apply Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    exact fun _ hx he => hx (Complex.ofReal_injective he)
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), g (z,a.2) = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℂ) hr'))] with z hz
    exact (hs _ (hn _ hz)).2 rfl
  apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self hr') hf
  rw [mem_ball,Prod.dist_eq] at ha
  exact (max_lt_iff.mp ha).1

namespace AnalyticPatch
variable (A : AnalyticPatch M p)

def lift (i : Fin 3) := rep i ∘ (chart i ∘ A.e)

theorem point_lift (hi : A.e a ∈ (chart i).source) :
    point (A.lift i a) = A.e a :=
  (point_eq (rep_ne i _)).trans ((chart i).left_inv hi)

theorem lift_hol (ha : a ∈ A.e.source) (hi : A.e a ∈ (chart i).source) :
    AnalyticAt ℂ (A.lift i) a :=
  (rep_analytic i _).comp (A.hol a ha i hi).1

theorem lift_immersion (ha : a ∈ A.e.source) (hi : A.e a ∈ (chart i).source)
    (e : ℂ × ℂ) (c : ℂ) (he : fderiv ℂ (A.lift i) a e = c • A.lift i a) : e = 0 := by
  let f := chart i ∘ A.e
  let g := A.e.symm ∘ (chart i).symm
  have hf : DifferentiableAt ℂ f a := (A.hol a ha i hi).1.differentiableAt
  have hg : DifferentiableAt ℂ g (f a) := (A.hol a ha i hi).2.differentiableAt
  have hj : g ∘ f =ᶠ[𝓝 a] id := by
    filter_upwards [A.e.open_source.mem_nhds ha,
      (A.e.continuousAt ha).preimage_mem_nhds ((chart i).open_source.mem_nhds hi)] with b hb hb'
    change A.e.symm ((chart i).symm (chart i (A.e b))) = b
    rw [(chart i).left_inv hb',A.e.left_inv hb]
  have hd := (hg.hasFDerivAt.comp a hf.hasFDerivAt).congr_of_eventuallyEq hj.symm
  have H : fderiv ℂ g (f a) (fderiv ℂ f a e) = e :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id _)) e
  change fderiv ℂ (rep i ∘ f) a e = c • rep i (f a) at he
  rw [fderiv_comp _ (rep_analytic i _).differentiableAt hf,ContinuousLinearMap.comp_apply] at he
  have hc : c = 0 := by simpa [ConeMetric.rep_fderiv] using (congrFun he i).symm
  rw [hc,zero_smul] at he
  have h : fderiv ℂ f a e = 0 := by
    have h₁ := (show ∀ i : Fin 3, i+1 ≠ i by decide) i
    have h₂ := (show ∀ i : Fin 3, i+2 ≠ i by decide) i
    have h₃ := (show ∀ i : Fin 3, i+2 ≠ i+1 by decide) i
    exact Prod.ext (by simpa [ConeMetric.rep_fderiv,h₁] using congrFun he (i+1))
      (by simpa [ConeMetric.rep_fderiv,h₂,h₃] using congrFun he (i+2))
  rw [h,map_zero] at H
  exact H.symm


theorem tangent (ht : F.Tangent M) (ha : a ∈ A.e.source)
    (hi : A.e a ∈ (chart i).source) (hr : a.1.im = 0) :
    pairing F (A.lift i a) (fderiv ℂ (A.lift i) a (0,1)) = 0 := by
  obtain ⟨S,u,hU,hu⟩ := ht _ ((A.flat _ ha).mpr hr)
  have hn := S.lift_nonradial hU (hu.mono fun _ h => by
    obtain ⟨hn,hp,_⟩ := h
    exact ⟨hn,hp⟩)
  have hs := S.slice_analytic i hi
  have he := (A.hol _ ha i hi).2
  let γ := (A.e.symm ∘ (chart i).symm) ∘ (chart i ∘ S.slice)
  have hγ : AnalyticAt ℂ γ 0 := by
    apply AnalyticAt.comp _ hs
    simpa only [Function.comp_apply,S.base] using he
  have h₀ : γ 0 = a := by simp only [γ,Function.comp_apply,S.base,(chart i).left_inv hi,
    A.e.left_inv ha]
  have ho : ∀ᶠ z in 𝓝 (0:ℂ), S.slice z ∈ (chart i).source ∧ S.slice z ∈ A.e.target :=
    S.slice_cont.self_of_nhds.preimage_mem_nhds
      (inter_mem ((chart i).open_source.mem_nhds (by rw [S.base]; exact hi))
        (A.e.open_target.mem_nhds (by rw [S.base]; exact A.e.map_source ha)))
  have hg : ∀ᶠ z in 𝓝 (0:ℂ), γ z ∈ A.e.source ∧ A.e (γ z) = S.slice z := by
    filter_upwards [ho] with z hz
    simp only [γ,Function.comp_apply,(chart i).left_inv hz.1]
    exact ⟨A.e.map_target hz.2,A.e.right_inv hz.2⟩
  have hreal : ∀ᶠ z in 𝓝 (0:ℂ), (γ z).1.im = 0 := by
    filter_upwards [hg,S.in_set] with z hz hm
    exact (A.flat _ hz.1).mp (by rwa [hz.2])
  have hfst := real_constant (analyticAt_fst.comp hγ) hreal
  let b := deriv (fun z => (γ z).2) 0
  have hd : HasDerivAt γ (b • ((0,1):ℂ × ℂ)) 0 := by
    have h : HasDerivAt (fun z => (γ z).1) 0 0 :=
      (hasDerivAt_const (0:ℂ) (γ 0).1).congr_of_eventuallyEq hfst
    have h' : HasDerivAt (fun z => (γ z).2) b 0 := (analyticAt_snd.comp hγ).differentiableAt.hasDerivAt
    simpa using h.prodMk h'
  have heq : u =ᶠ[𝓝 0] fun z => u z i • A.lift i (γ z) := by
    filter_upwards [hu,ho,hg] with z h hz hg
    obtain ⟨hn,hp,_⟩ := h
    have hq := (point_eq hn).trans hp
    have hnorm := Bundle.chart_normalize (i := i) hn (by rw [hq]; exact hz.1)
    rw [Function.comp_apply,hq,← hg.2] at hnorm
    exact hnorm
  have hL := (A.lift_hol ha hi).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have h' := ((hasDerivAt_pi.mp hU.differentiableAt.hasDerivAt i).smul hL).congr_of_eventuallyEq heq
  have hD := h'.deriv
  simp only [Function.comp_apply,h₀,map_smul] at hD
  have hq : u 0 = u 0 i • A.lift i a := by simpa [h₀] using heq.eq_of_nhds
  obtain ⟨hn',_,ht'⟩ := hu.self_of_nhds
  have hn₀ : u 0 i ≠ 0 := fun h => hn' (hq.trans (by rw [h,zero_smul]))
  have hb : b ≠ 0 := by
    intro h
    apply hn (deriv u 0 i / u 0 i)
    rw [hD]
    conv_lhs => arg 2; rw [hq]
    simp [h,smul_smul,div_mul_cancel₀ _ hn₀,lift]
  change pairing F (u 0) (deriv u 0) = 0 at ht'
  rw [hD] at ht'
  conv at ht' => lhs; arg 2; rw [hq]
  simp only [pairing_hom,pairing_add,pairing_smul,
    show pairing F (A.lift i a) (A.lift i a) = 0 from F.radial _,mul_zero,zero_add,add_zero] at ht'
  simpa [hn₀,hb] using ht'


end AnalyticPatch

theorem plaque_pairing_analytic (F : Form d) {L : ℂ × ℂ → Vec}
    (ha : AnalyticAt ℂ L a) (e : ℂ × ℂ) :
    AnalyticAt ℂ (fun q => pairing F (L q) (fderiv ℂ L q e)) a := by
  have hy : AnalyticAt ℂ (fun q => fderiv ℂ L q e) a :=
    ((ContinuousLinearMap.apply ℂ Vec e).analyticAt _).comp ha.fderiv
  exact Finset.analyticAt_sum _ fun j _ => ((F.analytic j _).comp ha).mul
    (((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp hy)

/-- The entire complexified family of plaques is tangent, even though
the initial hypothesis tests only one central disc at each real point. -/
theorem AnalyticLeviFlat.boxes (h : AnalyticLeviFlat M) (ht : F.Tangent M) :
    RealBoxes F M := by
  intro p hp
  obtain ⟨A⟩ := h.patches p hp
  obtain ⟨i,hi⟩ := chart_cover p
  have hi' : A.e 0 ∈ (chart i).source := by rwa [A.center]
  let g := fun q => pairing F (A.lift i q) (fderiv ℂ (A.lift i) q (0,1))
  have hs : ∀ᶠ a in 𝓝 (0:ℂ × ℂ), a ∈ A.e.source ∧ A.e a ∈ (chart i).source :=
    (A.e.open_source.eventually_mem A.src).and
      ((A.e.continuousAt A.src).eventually ((chart i).open_source.eventually_mem hi'))
  have hg : ∀ᶠ a in 𝓝 (0:ℂ × ℂ), g a = 0 :=
    extend_transverse (plaque_pairing_analytic F (A.lift_hol A.src hi') (0,1))
      (hs.mono fun _ h => A.tangent ht h.1 h.2)
  obtain ⟨U,hU,ho,h₀⟩ := _root_.mem_nhds_iff.mp (hs.and hg)
  let T := A.e.target ∩ A.e.symm ⁻¹' U
  have hT : IsOpen T := A.e.symm.isOpen_inter_preimage ho
  have hp' : p ∈ T := by
    rw [← A.center]
    exact ⟨A.e.map_source A.src,by rw [mem_preimage,A.e.left_inv A.src]; exact h₀⟩
  refine ⟨⟨A.lift i,U,T,ho,hT,fun _ ha => A.lift_hol (hU ha).1.1 (hU ha).1.2,
    fun _ _ => rep_ne i _,fun _ ha => A.lift_immersion (hU ha).1.1 (hU ha).1.2,
    ?_,fun _ ha => (hU ha).2,?_⟩,hp'⟩
  · intro a ha
    rw [A.point_lift (hU ha).1.2]
    exact A.flat _ (hU ha).1.1
  · intro y _ hy
    exact ⟨A.e.symm y,hy.2,(A.point_lift (hU hy.2).1.2).trans (A.e.right_inv hy.1)⟩

end Levi.ConePencil
