import Levi.PencilParametric

/-!
# The exceptional residue from bounded vertical derivatives

The solved pencil is only defined on ordinary fibers. In the second chart
we use its actual logarithm on the punctured base. The leading term is
computed with the zero logarithm and the bounded vertical derivatives
contribute only lower-order terms. No metric at the missing parameter or
differentiability in that parameter is needed.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped ContDiff Classical

variable {d : ℕ} {F : Form d} {M : Set P} {t w : ℂ} {p : ℂ × ℂ}

namespace SolvedPencil

variable (S : SolvedPencil F M)

/-- The regularized logarithms after switching the base coordinate. -/
def finiteLog (p : ℂ × ℂ) : ℝ :=
  S.U (p.1⁻¹,finiteW p) - Real.log ‖p.1^(d+2)‖

def centerLog (p : ℂ × ℂ) : ℝ := S.localU 0 (p.1⁻¹,p.1*p.2)

theorem centerLog_eq (ht : p.1 ≠ 0) (hu : p.2 ≠ 0) :
    S.centerLog p = S.U (p.1⁻¹,centerW p) - Real.log ‖p.1^(d+2)‖ +
      Real.log ‖p.2⁻¹^(d+2)‖ := by
  have h := norm_ne_zero_iff.mpr (pow_ne_zero (d+2) (inv_ne_zero ht))
  have k := norm_ne_zero_iff.mpr (pow_ne_zero (d+2) (inv_ne_zero hu))
  simp only [centerLog,localU,if_neg (mul_ne_zero ht hu),flipUnit,add_zero,sub_zero,
    mul_inv_rev,centerW,div_eq_mul_inv,mul_pow,norm_mul,Real.log_mul k h]
  simp only [inv_pow,norm_inv,Real.log_inv]
  ring

theorem OrdinaryEstimates.affine_diff {S : SolvedPencil F M}
    {ht : t ∉ badParameters F M} (E : S.OrdinaryEstimates t ht)
    (hw : affinePoint (t,w) ∉ M) : DifferentiableAt ℝ S.U (t,w) := by
  obtain ⟨i,hi,hs⟩ := (S t ht).domains.covers w hw
  let a := (S t ht).domains.a i
  have hd : DifferentiableAt ℝ (S.localU a) (t,(w-a)⁻¹) :=
    Complex.reCLM.differentiableAt.comp _ ((E.metric i _ hs).smooth.differentiableAt le_rfl)
  simpa using S.unflip_diff a (p := (t,(w-a)⁻¹)) (inv_ne_zero (sub_ne_zero.mpr hi)) hd

theorem good_inverse (hk : IsCompact (badParameters F M)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ ∉ badParameters F M :=
  tendsto_inv₀_nhdsWithin_ne_zero (Bornology.isBounded_def.mp hk.isBounded)

private theorem target_diff (ht : t ≠ 0) {hg : t⁻¹ ∉ badParameters F M}
    (E : S.OrdinaryEstimates t⁻¹ hg) (hp : F.A ![1,t,w] 2 = 0) :
    DifferentiableAt ℝ S.U (t⁻¹,w/t) := by
  have he : ![1,t,w] = t • (![t⁻¹,1,w/t] : Vec) := by
    funext i
    match i with
    | 0 => exact (mul_inv_cancel₀ ht).symm
    | 1 => exact (mul_one t).symm
    | 2 => exact (mul_div_cancel₀ _ ht).symm
  rw [he,F.hom] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ht)
  exact E.affine_diff fun h => hg (.inr ⟨_,⟨h,hz⟩,rfl⟩)

private theorem switch_diff {W : ℂ × ℂ → ℂ} (ht : p.1 ≠ 0)
    (hW : AnalyticAt ℂ W p) (h : DifferentiableAt ℝ S.U (p.1⁻¹,W p)) :
    DifferentiableAt ℝ (fun q => S.U (q.1⁻¹,W q) - Real.log ‖q.1^(d+2)‖) p := by
  have hf : AnalyticAt ℂ (fun q => (q.1⁻¹,W q)) p := (analyticAt_fst.inv ht).prod hW
  have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1^(d+2)) p := analyticAt_fst.pow _
  have hn := pow_ne_zero (d+2) ht
  exact (h.comp p (hf.differentiableAt.restrictScalars ℝ)).sub
    (((hg.differentiableAt.restrictScalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn))

private theorem finite_change (ht : p.1 ≠ 0) {hg : p.1⁻¹ ∉ badParameters F M}
    (E : S.OrdinaryEstimates p.1⁻¹ hg) (hp : (finiteFamily F S.finiteLog).P p = 0) :
    SwitchMetric d S.finiteLog S.U p finiteW := by
  have h := S.target_diff (w := p.2) ht E hp
  exact ⟨S.switch_diff (W := finiteW) ht (analyticAt_snd.div analyticAt_fst ht) h,
    h,Eventually.of_forall fun _ => rfl⟩

private theorem center_change (ht : p.1 ≠ 0) (hu : p.2 ≠ 0)
    {hg : p.1⁻¹ ∉ badParameters F M} (E : S.OrdinaryEstimates p.1⁻¹ hg)
    (hp : pencilP F.A p = 0) :
    SwitchMetric d (centerFamily F S.centerLog).U S.U p centerW ∧
    DifferentiableAt ℝ S.centerLog p := by
  have hz : F.A ![1,p.1,p.2⁻¹] 2 = 0 := by
    rw [pencilP,div_eq_zero_iff,neg_eq_zero] at hp
    exact hp.resolve_right (pow_ne_zero _ hu)
  have h := S.target_diff ht E hz
  have hd := S.switch_diff (W := centerW) ht
    ((analyticAt_snd.inv hu).div analyticAt_fst ht) h
  have he : (centerFamily F S.centerLog).U =ᶠ[𝓝 p]
      fun q => S.U (q.1⁻¹,centerW q) - Real.log ‖q.1^(d+2)‖ := by
    filter_upwards [continuousAt_fst.eventually_ne ht,continuousAt_snd.eventually_ne hu]
      with q hq hv
    exact (congrArg (· - Real.log ‖q.2⁻¹^(d+2)‖) (S.centerLog_eq hq hv)).trans
      (add_sub_cancel_right _ _)
  have hs := hd.congr_of_eventuallyEq he
  refine ⟨⟨hs,h,?_⟩,?_⟩
  · exact ((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun v => (p.1,v)) p.2).tendsto.eventually he).filter_mono
        nhdsWithin_le_nhds
  · have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2⁻¹^(d+2)) p :=
      (analyticAt_snd.inv hu).pow _
    have hn := pow_ne_zero (d+2) (inv_ne_zero hu)
    have hu' := ((hg.differentiableAt.restrictScalars ℝ).norm ℂ hn).log
      (norm_ne_zero_iff.mpr hn)
    exact (hs.add hu').congr_of_eventuallyEq (Eventually.of_forall fun _ =>
      (sub_add_cancel _ _).symm)

/-- A bound measured entirely on fibers over nonzero parameters. -/
def GradientBound (H : ℂ × ℂ → ℝ) (w : ℂ) : Prop :=
  ∃ K : ℝ, ∀ᶠ p in 𝓝 ((0,w) : ℂ × ℂ), p.1 ≠ 0 → ‖fiberU H p.1 p.2‖ ≤ K

private theorem scaled_bound {g : ℂ → ℂ} {K : ℝ}
    (hg : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖g t‖ ≤ K) :
    Tendsto (fun t => t * g t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖t‖ * K) (𝓝[≠] (0:ℂ)) (𝓝 0) by
    simpa using ht.norm.mul_const K)
  filter_upwards [hg] with t ht'
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ht' (norm_nonneg _)

private theorem scaled_frame {P Q : ℂ × ℂ → ℂ} {H : ℂ × ℂ → ℝ} {s : ℂ → ℂ}
    (hp : AnalyticAt ℂ P (0,w)) (hq : AnalyticAt ℂ Q (0,w))
    (hn : fderiv ℂ P (0,w) (0,1) ≠ 0)
    (hc : ContinuousAt s 0) (hs : s 0 = w) (hb : GradientBound H w)
    (hd : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ H (t,s t)) :
    Tendsto (fun t => t * frameCoeff P Q H (t,s t)) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => (t,s t)) (𝓝[≠] 0) (𝓝 (0,w)) :=
    (show Tendsto (fun t => (t,s t)) (𝓝 0) (𝓝 (0,w)) by
      simpa [hs] using (continuousAt_id.prodMk hc).tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨K,hK⟩ := hb
  let g (t : ℂ) := metricDerivative H (t,s t)
  have hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖g t‖ ≤ K := by
    filter_upwards [ht.eventually hK,hd,self_mem_nhdsWithin] with t hk hd' ht'
    rw [show g t = _ from metricDerivative_fiberU hd']
    exact hk ht'
  have hg₂ := scaled_bound (g := fun t => g t ^ 2) (K := K^2) (hg.mono fun t h => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h _)
  have dh {A : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ A (0,w)) (v : ℂ × ℂ) :
      Tendsto (fun t => fderiv ℂ A (t,s t) v) (𝓝[≠] 0) (𝓝 (fderiv ℂ A (0,w) v)) :=
    ((((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv).continuousAt.tendsto).comp ht
  have hc' := (dh hp (1,0)).sub (dh hq (0,1))
  have hq' : Tendsto (fun t => Q (t,s t)) (𝓝[≠] 0) (𝓝 (Q (0,w))) :=
    hq.continuousAt.tendsto.comp ht
  have h := ((((hq'.const_mul 2).mul hg₂).sub ((hc'.const_mul 2).mul
    (scaled_bound hg))).div (dh hp (0,1)) hn)
  rw [mul_zero,mul_zero,sub_zero,zero_div] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [g,frameCoeff,coeff,Pi.div_apply]
  ring

variable (hord : ∀ t, ∀ ht : t ∉ badParameters F M, S.OrdinaryEstimates t ht)
  (hk : IsCompact (badParameters F M))
include hord hk in
private theorem ordinary (hw : (finiteFamily F S.finiteLog).p 0 w = 0)
    (hs : deriv ((finiteFamily F S.finiteLog).p 0) w ≠ 0)
    (hb : GradientBound S.finiteLog w) :
    ∃ s : ℂ → ℂ, s 0 = w ∧ ContinuousAt s 0 ∧
      Tendsto (fun t => t * ((finiteFamily F S.finiteLog).root s).B t) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ChartTransition (finiteFamily F S.finiteLog) (affineFamily F S.U)
        (t,s t) (fun x => x⁻¹) finiteW (switchUnit d) := by
  let G := finiteFamily F S.finiteLog
  have hp : AnalyticAt ℂ G.P (0,w) := finite_hol F _ 2
  have hq : AnalyticAt ℂ G.Q (0,w) := finite_hol F _ 1
  have hn : fderiv ℂ G.P (0,w) (0,1) ≠ 0 := by
    have ha := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_const w (0 : ℂ)).prodMk (hasDerivAt_id' w))
    exact ha.deriv ▸ hs
  obtain ⟨s,hs,h₀,hr,_⟩ := root_germ hp hw hn
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ChartTransition G (affineFamily F S.U)
      (t,s t) (fun x => x⁻¹) finiteW (switchUnit d) := by
    filter_upwards [good_inverse hk,hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t ht hg ht₀
    exact finite_switch ht₀ hg.1 hg.2 (S.finite_change ht₀ (hord _ ht) hg.1)
  refine ⟨s,h₀,hs.continuousAt,?_,he⟩
  have h := scaled_frame hp hq hn hs.continuousAt h₀ hb (he.mono fun _ h => h.sourceU)
  refine h.congr' (he.mono fun t ht => ?_)
  exact congrArg (t * ·) (moving_frame (p := (t,s t)) (F := G) (s := s) rfl ht.sourceP ht.sourceQ ht.sourceU).symm


include hord hk in
private theorem central (hF : AtCenter F) (hb : GradientBound S.centerLog 0) :
    ∃ s : ℂ → ℂ, s 0 = 0 ∧ ContinuousAt s 0 ∧
      Tendsto (fun t => t * frameCoeff (centerFamily F S.centerLog).P
        (centerFamily F S.centerLog).Q (centerFamily F S.centerLog).U (t,s t))
          (𝓝[≠] 0) (𝓝 (((d : ℂ)+2)^2/2)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), s t ≠ 0 ∧ ChartTransition (centerFamily F S.centerLog)
        (affineFamily F S.U) (t,s t) (fun x => x⁻¹) centerW (switchUnit d) := by
  let A := centerA F.A
  let C := centerC F.A
  have hA (p : ℂ × ℂ) : AnalyticAt ℂ A p := centered_hol F p 0
  have hC (p : ℂ × ℂ) : AnalyticAt ℂ C p := centered_hol F p 1
  obtain ⟨s,hs,h₀,hr,hu,_⟩ := exceptional_branch (hA 0) (hC 0) hF.tangent hF.simple
  have ht : Tendsto (fun t => (t,s t)) (𝓝[≠] 0) (𝓝 (0 : ℂ × ℂ)) :=
    (show Tendsto (fun t => (t,s t)) (𝓝 0) (𝓝 ((0,0) : ℂ × ℂ)) by
      simpa [h₀] using (continuousAt_id.prodMk hs.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (s t ≠ 0 ∧ ChartTransition (centerFamily F S.centerLog)
      (affineFamily F S.U) (t,s t) (fun x => x⁻¹) centerW (switchUnit d)) ∧
      DifferentiableAt ℝ S.centerLog (t,s t) := by
    filter_upwards [good_inverse hk,hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      ht.eventually hF.simple_pencil] with t ht' hv ht₀ hd
    change t ≠ 0 at ht₀
    have hn : s t ≠ 0 := by
      intro h
      have hx : blowDown (t,s t) = 0 := by simp [h,blowDown]
      rw [vertical,hx,show A 0 = 0 from hF.tangent,zero_add] at hv
      exact (mul_ne_zero ht₀ hF.regular) hv
    have hp : pencilP F.A (t,s t) = 0 := by
      rw [(homogeneous_transition (p := (t,s t)) F.hom F.radial hn).1]
      exact mul_eq_zero_of_right _ hv
    obtain ⟨hm,hh⟩ := S.center_change (p := (t,s t)) ht₀ hn (hord _ ht') hp
    exact ⟨⟨hn,center_switch ht₀ hn hp (hd hn hp) hm⟩,hh⟩
  refine ⟨s,h₀,hs.continuousAt,?_,he.mono fun _ h => h.1⟩
  let B (t : ℂ) := pencilTerm (d+2) A C (fun _ => 0) (t,s t)
  have E : ExceptionalChart d B := by
    refine ⟨A,C,fun _ => 0,fun _ => 0,hA _,hC _,hF.tangent,hF.regular,hF.simple,
      continuousAt_const,continuousAt_const,?_⟩
    filter_upwards [hu] with p hh _ _ hv
    exact (congrArg (pencilTerm (d+2) A C (fun _ => 0)) (show (p.1,s p.1) = p from Prod.ext rfl (hh hv).symm)).trans
      (add_zero _).symm
  have hp : AnalyticAt ℂ (vertical A C) 0 := vertical_analytic (hA _) (hC _)
  have hq : AnalyticAt ℂ (horizontal C) 0 :=
    analyticAt_snd.mul ((hC _).comp (blowDown_analytic _))
  have hn : verticalDeriv A C 0 ≠ 0 := by
    simpa [verticalDeriv,vertical_fderiv_zero (hA 0) (hC 0)] using
      (show fderiv ℂ A 0 (1,0) ≠ 0 from hF.simple)
  have hc : ContinuousAt (verticalDeriv A C) 0 :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp hp.fderiv).continuousAt
  have h := E.residue.add (scaled_frame (w := 0) hp hq hn hs.continuousAt h₀ hb
    (he.mono fun _ h => h.2))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,he,ht.eventually (hc.eventually_ne hn)]
    with t hv hh hw
  have hn := hh.1.1
  change t * B t + t * frameCoeff (vertical A C) (horizontal C) S.centerLog (t,s t) =
    t * frameCoeff (pencilP F.A) (pencilQ F.A)
      (fun q => S.centerLog q - Real.log ‖q.2⁻¹^(d+2)‖) (t,s t)
  rw [homogeneous_pencilTerm F.hom F.radial (hA _) (hC _) hh.2 hn hv]
  unfold B
  rw [pencilTerm_split _ _ (hA _).differentiableAt (hC _).differentiableAt hn hw,
    pencilTerm_split _ _ (hA _).differentiableAt (hC _).differentiableAt hn hw]
  simp only [coeff,frameCoeff,curl,verticalDeriv]
  ring


private theorem separate {ι : Type*} [Finite ι] (s : ι → ℂ → ℂ)
    (hc : ∀ i, ContinuousAt (s i) 0) (hi : Function.Injective (fun i => s i 0))
    {σ : ℂ → ℂ} (hσ : ContinuousAt σ 0) (h₀ : σ 0 = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), σ t ≠ 0 →
      Function.Injective (fun a : Option ι =>
        a.elim (centerW (t,σ t)) (fun i => finiteW (t,s i t))) := by
  have hne : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, σ t * s i t ≠ 1 :=
    eventually_all.mpr fun i => (hσ.mul (hc i)).eventually_ne (by simp [h₀])
  have hi' := eventually_injective_at (a := fun t i => s i t) hc hi
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds,hi'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hp hi₁ hz hu
  change t ≠ 0 at hz
  have he (i : ι) : centerW (t,σ t) ≠ finiteW (t,s i t) := by
    intro he
    have h₁ : (σ t)⁻¹ = s i t := (div_left_inj' hz).mp he
    exact hp i (by rw [← h₁,mul_inv_cancel₀ hu])
  intro i j hij
  cases i <;> cases j
  · rfl
  · exact False.elim (he _ hij)
  · exact False.elim (he _ hij.symm)
  · exact congrArg some (hi₁ ((div_left_inj' hz).mp hij))

include hord hk in
/-- Inversion of the actual affine coefficient has the required residue
as soon as the regularized vertical derivatives are locally bounded. -/
theorem residue (hF : AtCenter F)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0)
    (hc : GradientBound S.centerLog 0)
    (hf : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 → GradientBound S.finiteLog w) :
    Tendsto (fun t => t * invertForm (baseSum (affineFamily F S.U)) t)
      (𝓝[≠] 0) (𝓝 (((d : ℂ)+2)^2/2)) := by
  obtain ⟨a,hd,ha⟩ := hF.exact_finite_roots S.finiteLog hs
  obtain ⟨σ,h₀,hσ,hB,hc⟩ := S.central hord hk hF hc
  choose s h₁ h₂ h₃ h₄ using fun i : ↥a =>
    S.ordinary hord hk ((ha i).mp i.2) (hs _ ((ha i).mp i.2)) (hf _ ((ha i).mp i.2))
  have hi : Function.Injective (fun i => s i 0) :=
    fun i j hij => Subtype.ext ((h₁ i).symm.trans (hij.trans (h₁ j)))
  let R (t : ℂ) := ∑ i, ((finiteFamily F S.finiteLog).root (s i)).B t
  have hR : Tendsto (fun t => t * R t) (𝓝[≠] 0) (𝓝 0) := by
    simpa [R,Finset.mul_sum] using tendsto_finset_sum Finset.univ (fun i _ => h₃ i)
  have h := hB.add hR
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hc,separate s h₂ hi hσ h₀,eventually_all.mpr h₄,self_mem_nhdsWithin]
    with t hct hh he ht
  let p := (t,σ t)
  let b : Option ↥a → ℂ := fun o => o.elim (centerW p) (fun i => finiteW (t,s i t))
  have hcard : Fintype.card (Option ↥a) = d := by rw [Fintype.card_option,Fintype.card_coe,hd]
  have hz (j : Option ↥a) : (affineFamily F S.U).p t⁻¹ (b j) = 0 := by
    cases j with
    | none => exact hct.2.target_root
    | some i => exact (he i).target_root
  have hsum := hF.sum_eq S.U _ b hcard (hh hct.1) hz
  rw [Fintype.sum_option] at hsum
  have hcent := hct.2.center (switchUnit_vertical d p) (s := fun _ => centerW p) rfl
  change t * frameCoeff (pencilP F.A) (pencilQ F.A)
    (fun q => S.centerLog q - Real.log ‖q.2⁻¹^(d+2)‖) (t,σ t) + t * R t =
    t * invertForm (baseSum (affineFamily F S.U)) t
  rw [← mul_add,hcent]
  apply congrArg (t * ·)
  rw [invertForm,invertForm,hsum,neg_add,add_div]
  congr 1
  unfold R
  rw [← Finset.sum_neg_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi' := (he i).moving (switchUnit_vertical d _)
    (s := s i) (t := fun _ => b (some i)) rfl rfl
  change t ≠ 0 at ht
  dsimp only at hi'
  rw [hi', (hasDerivAt_inv ht).deriv]
  unfold contribution
  simp only [div_eq_mul_inv,neg_mul,mul_neg,mul_comm]

include hord in
/-- Variant of the pencil obstruction with a punctured-base estimate
instead of a differentiable extension across the exceptional fiber. -/
theorem no_estimates_of_bounds (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0)
    (hdeg : ∀ z ∈ badParameters F M, Degeneration F M S.U (badParameters F M) z)
    (hc : GradientBound S.centerLog 0)
    (hf : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 → GradientBound S.finiteLog w) :
    False := by
  have hm : (multiples F).Finite := hF.finite_multiple (fun _ => 0) (fun _ => 0) hs
  have ht : Thin (badParameters F M) := (Thin.of_finite hm).union hM.thin
  have hk : IsCompact (badParameters F M) := hm.isCompact.union hM.compact_values
  have hsimp : ∀ t ∉ badParameters F M, SimpleSlice (affineFamily F S.U) t :=
    fun _ ht w hw hw' => ht (.inl ⟨w,hw,hw'⟩)
  have hp (z : ℂ) (hz : z ∉ badParameters F M) :
      PositiveAt (baseSum (affineFamily F S.U)) z :=
    (((hord z hz).cuts hF hM hk.isClosed).regular hF (hsimp z hz)).positive hF
  obtain ⟨G,hG,hpos,hagree⟩ := extend_coefficient ht hk hp
    (fun z hz => (hdeg z hz).has_limit hF hM hsimp S.curvature)
  have hlim := inverse_chart_limit (S.residue hord hk hF hs hc hf)
    (hagree.trans (invertForm_change _))
  apply no_positive_residue hG ht hpos (a := ((d:ℝ) + 2)^2/2) (by positivity)
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using hlim

end SolvedPencil
end Levi.ConePencil
