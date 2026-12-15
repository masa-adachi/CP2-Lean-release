import Levi.PencilOmittedFamily
import Levi.PencilIntrinsic

/-!
# Holomorphic continuation on a collar of a transverse member

Pull a real first integral to a bounded pencil chart. Inverting the pair
of base projection and first integral produces holomorphic transport,
which preserves the actual real hypersurface and follows the foliation.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}
  {z b a : ℂ} {G : MetricFamily} {V : Set (ℂ × ℂ)} {f T : ℂ × ℂ → ℂ}

def omittedReal (K : Set P) (a : ℂ) : Set (ℂ × ℂ) :=
  {p | omittedPoint p.1 a p.2 ∈ K}

/-- First integral of the lifted holomorphic foliation near an ordinary
point. It identifies the hypersurface with a real slice. -/
structure TransverseIntegral (G : MetricFamily) (V : Set (ℂ × ℂ)) (f : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : Prop where
  hol : AnalyticAt ℂ f p
  holP : AnalyticAt ℂ G.P p
  holQ : AnalyticAt ℂ G.Q p
  regular : G.P p ≠ 0
  real : ∀ᶠ q in 𝓝 p, q ∈ V ↔ (f q).im = 0
  tangent : ∀ᶠ q in 𝓝 p, ∀ e : ℂ × ℂ,
    fderiv ℂ f q e = 0 ↔ G.P q * e.2 + G.Q q * e.1 = 0

private def originalLift (v w u : Vec) (a : ℂ) (p : ℂ × ℂ) : Vec :=
  p.2 • (p.1 • w + u + a • v) + v

private theorem originalLift_eq (v w u : Vec) (a : ℂ) (p : ℂ × ℂ) :
    originalLift v w u a p = centeredMap v w u (omittedLift p.1 a p.2) := by
  rw [omittedLift,map_add,map_smul]
  simp [originalLift,centeredMap_apply]

private theorem lift_nonzero (t a s : ℂ) : omittedLift t a s ≠ 0 := by
  by_cases hs : s = 0
  · simp [omittedLift,hs]
  apply nonzero_of_coord (i := 1)
  simpa [omittedLift] using hs

private theorem originalLift_hol (v w u : Vec) (a : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (originalLift v w u a) p :=
  (analyticAt_snd.smul (((analyticAt_fst.smul analyticAt_const).add
    analyticAt_const).add analyticAt_const)).add analyticAt_const

private theorem originalLift_pairing (F : Form d) (v w u : Vec) (a : ℂ)
    (U : ℂ × ℂ → ℝ) (p e : ℂ × ℂ) :
    pairing F (originalLift v w u a p) (fderiv ℂ (originalLift v w u a) p e) =
      (omittedFamily (centeredForm F v w u) a U).P p * e.2 +
      (omittedFamily (centeredForm F v w u) a U).Q p * e.1 := by
  have he : fderiv ℂ (originalLift v w u a) p e =
      p.2 • (e.1 • w) + e.2 • (p.1 • w + u + a • v) := by
    have hd := (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).smul
      ((((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).smul (hasFDerivAt_const w p)).add_const u).add_const
        (a • v))
    unfold originalLift
    rw [(hd.add_const v).fderiv]
    simp
  rw [he,originalLift_eq]
  simp only [omittedFamily,omittedP,pairing_add,pairing_smul,centeredForm]
  simp [pairing,Fin.sum_univ_three]
  ring

theorem RealBoxes.omitted_integral (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (U : ℂ × ℂ → ℝ)
    (hm : omittedPoint z a b ∈ recenter K v w u)
    (hp : omittedP (centeredForm F v w u) z a b ≠ 0) :
    ∃ f, TransverseIntegral (omittedFamily (centeredForm F v w u) a U)
      (omittedReal (recenter K v w u) a) f (z,b) := by
  let g := originalLift v w u a
  have hn : g (z,b) ≠ 0 := by
    rw [show g (z,b) = _ from originalLift_eq v w u a (z,b)]
    exact fun hz => lift_nonzero z a b (hc.invertible.1 (hz.trans (map_zero _).symm))
  have he (p : ℂ × ℂ) : p ∈ omittedReal (recenter K v w u) a ↔ point (g p) ∈ K := by
    rw [show g p = _ from originalLift_eq v w u a p]
    exact hc.mem_recenter (lift_nonzero _ _ _)
  obtain ⟨H,hH,_,hreal⟩ := h.firstIntegral hr hn ((he _).mp hm)
  have hg : AnalyticAt ℂ g (z,b) := originalLift_hol _ _ _ _ _
  refine ⟨H ∘ g,hH.comp hg,omittedFamily_holP _ _ _ _,omittedFamily_holQ _ _ _ _,hp,
    (hg.continuousAt.eventually hreal).mono (fun p h => (he p).trans h.1),?_⟩
  filter_upwards [hg.continuousAt.eventually hreal,
    hg.continuousAt.eventually hH.eventually_analyticAt] with p hp ha
  intro e
  rw [fderiv_comp p ha.differentiableAt (originalLift_hol _ _ _ _ p).differentiableAt,
    ContinuousLinearMap.comp_apply,hp.2,originalLift_pairing F v w u a U p e]

namespace TransverseIntegral
variable {p : ℂ × ℂ} (I : TransverseIntegral G V f p)

include I in
theorem vertical : fderiv ℂ f p (0,1) ≠ 0 := by
  rw [Ne,I.tangent.self_of_nhds]
  simpa using I.regular

include I in
theorem nearby : ∀ᶠ q in 𝓝 p, TransverseIntegral G V f q := by
  filter_upwards [I.hol.eventually_analyticAt,I.holP.eventually_analyticAt,
    I.holQ.eventually_analyticAt,I.holP.continuousAt.eventually_ne I.regular,
    I.real.eventually_nhds,I.tangent.eventually_nhds] with q hf hp hq hn hr ht
  exact ⟨hf,hp,hq,hn,hr,ht⟩

end TransverseIntegral

/-- Joint holomorphic transport on a uniform collar. -/
structure CollarMotion (G : MetricFamily) (V : Set (ℂ × ℂ)) (z : ℂ) (B : Set ℂ) where
  T : ℂ × ℂ → ℂ
  r : ℝ
  pos : 0 < r
  W : Set ℂ
  opened : IsOpen W
  covers : B ⊆ W
  initial : ∀ w ∈ W, T (z,w) = w
  hol : ∀ t ∈ ball z r, ∀ w ∈ W, AnalyticAt ℂ T (t,w)
  vertical : ∀ t ∈ ball z r, ∀ w ∈ W, fderiv ℂ T (t,w) (0,1) ≠ 0
  regular : ∀ t ∈ ball z r, ∀ w ∈ W, G.P (t,T (t,w)) ≠ 0
  boundary : ∀ t ∈ ball z r, ∀ w ∈ W, (t,T (t,w)) ∈ V ↔ (z,w) ∈ V
  ode : ∀ t ∈ ball z r, ∀ w ∈ W,
    fderiv ℂ T (t,w) (1,0) = -(G.Q (t,T (t,w)) / G.P (t,T (t,w)))

namespace TransverseIntegral
variable {p : ℂ × ℂ} (I : TransverseIntegral G V f p)

/-- In the inverse chart the horizontal coordinate is unchanged. -/
theorem inverse_chart_of_vertical (hf : AnalyticAt ℂ f p)
    (hv : fderiv ℂ f p (0,1) ≠ 0) :
    ∃ e : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), p ∈ e.source ∧
      (∀ q, e q = (q.1,f q)) ∧ AnalyticAt ℂ (⇑e.symm) (p.1,f p) := by
  let F (q : ℂ × ℂ) := (q.1,f q)
  have hF : AnalyticAt ℂ F p := analyticAt_fst.prod hf
  have hker (v : ℂ × ℂ) (hzero : fderiv ℂ F p v = 0) : v = 0 := by
    rw [show fderiv ℂ F p = _ from
      (hasFDerivAt_fst.prodMk hf.differentiableAt.hasFDerivAt).fderiv] at hzero
    have hv₁ : v.1 = 0 := congrArg Prod.fst hzero
    have hv₂ : fderiv ℂ f p v = 0 := congrArg Prod.snd hzero
    have hs : v.2 • ((0,1) : ℂ × ℂ) = v := by apply Prod.ext <;> simp [hv₁]
    rw [← hs,map_smul,smul_eq_mul] at hv₂
    exact Prod.ext hv₁ ((mul_eq_zero.mp hv₂).resolve_right hv)
  have hi : Function.Injective (fderiv ℂ F p).toLinearMap := by
    intro q q' h
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr h))
  let L := (LinearEquiv.ofBijective (fderiv ℂ F p).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt F (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) p := hF.hasStrictFDerivAt
  let e := hs.toPartialHomeomorph F
  have hp : p ∈ e.source := hs.mem_toPartialHomeomorph_source
  exact ⟨e,hp,fun _ => rfl,e.analyticAt_symm' (i := L) hp hF rfl⟩

include I in
theorem inverse_chart :
    ∃ e : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), p ∈ e.source ∧
      (∀ q, e q = (q.1,f q)) ∧ AnalyticAt ℂ (⇑e.symm) (p.1,f p) := by
  exact inverse_chart_of_vertical I.hol I.vertical

end TransverseIntegral

/-- A single transported point with the required jet identities. -/
structure LeafTransport (G : MetricFamily) (V : Set (ℂ × ℂ)) (z : ℂ)
    (T : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Prop where
  hol : AnalyticAt ℂ T p
  vertical : fderiv ℂ T p (0,1) ≠ 0
  regular : G.P (p.1,T p) ≠ 0
  boundary : (p.1,T p) ∈ V ↔ (z,p.2) ∈ V
  ode : fderiv ℂ T p (1,0) = -(G.Q (p.1,T p) / G.P (p.1,T p))

namespace TransverseIntegral
variable (I : TransverseIntegral G V f (z,b))

include I in
theorem local_motion :
    ∃ T, (∀ᶠ w in 𝓝 b, T (z,w) = w) ∧ ∀ᶠ p in 𝓝 (z,b), LeafTransport G V z T p := by
  obtain ⟨e,he,hf,hg⟩ := I.inverse_chart
  let k (p : ℂ × ℂ) := (p.1,f (z,p.2))
  let T (p : ℂ × ℂ) := (e.symm (k p)).2
  have hz : Tendsto (fun w => (z,w)) (𝓝 b) (𝓝 (z,b)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi : (fun w => T (z,w)) =ᶠ[𝓝 b] id := by
    filter_upwards [hz.eventually (e.eventually_left_inverse he)] with w hw
    simpa only [T,k,hf] using congrArg Prod.snd hw
  have hk : AnalyticAt ℂ k (z,b) := analyticAt_fst.prod
    (I.hol.comp (f := fun p : ℂ × ℂ => (z,p.2)) (analyticAt_const.prod analyticAt_snd))
  have hT : AnalyticAt ℂ T (z,b) := analyticAt_snd.comp
    ((show AnalyticAt ℂ (⇑e.symm) (k (z,b)) from hg).comp hk)
  have hT₀ : T (z,b) = b := hi.eq_of_nhds
  let m (p : ℂ × ℂ) := (p.1,T p)
  have hm : Tendsto m (𝓝 (z,b)) (𝓝 (z,b)) := by
    simpa [m,hT₀] using (continuousAt_fst.prodMk hT.continuousAt).tendsto
  have hn : ∀ᶠ p in 𝓝 (z,b), fderiv ℂ T p (0,1) ≠ 0 := by
    have hd : fderiv ℂ T (z,b) (0,1) = 1 :=
      (hT.differentiableAt.hasFDerivAt.comp_hasDerivAt b
        ((hasDerivAt_const b z).prodMk (hasDerivAt_id' b))).deriv.symm.trans
        (hi.deriv_eq.trans (deriv_id _))
    exact ((ContactDivision.analyticW hT).continuousAt.eventually_ne (show contactW T (z,b) ≠ 0 from hd.trans_ne one_ne_zero))
  have ht : k (z,b) ∈ e.target := by simpa [k,hf] using e.map_source he
  have hs : f ∘ m =ᶠ[𝓝 (z,b)] fun p => f (z,p.2) := by
    filter_upwards [hk.continuousAt.eventually (e.eventually_right_inverse ht)] with p hp
    rw [hf] at hp
    have hx := congrArg Prod.fst hp.symm
    have he' : m p = e.symm (k p) := Prod.ext hx rfl
    rw [Function.comp_apply,he']
    exact congrArg Prod.snd hp
  have hb : Tendsto (fun p : ℂ × ℂ => (z,p.2)) (𝓝 (z,b)) (𝓝 (z,b)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
  refine ⟨T,hi,?_⟩
  filter_upwards [hT.eventually_analyticAt,hn,hm.eventually I.nearby,
    hb.eventually I.nearby,hs.eventually_nhds] with p hp hv h₁ h₂ hs'
  refine ⟨hp,hv,h₁.regular,(h₁.real.self_of_nhds.trans ?_).trans h₂.real.self_of_nhds.symm,?_⟩
  · rw [show f (m p) = f (z,p.2) from hs'.self_of_nhds]
  · have hd := (show f ∘ m =ᶠ[𝓝 p] fun q => f (z,q.2) from hs').fderiv_eq (𝕜 := ℂ)
    have hm' : HasFDerivAt m _ p :=
      hasFDerivAt_fst.prodMk hp.differentiableAt.hasFDerivAt
    have hzero : fderiv ℂ f (m p) (1,fderiv ℂ T p (1,0)) = 0 := by
      have he₁ := (h₁.hol.differentiableAt.hasFDerivAt.comp p hm').fderiv
      have hr : HasFDerivAt (fun q : ℂ × ℂ => (z,q.2)) (𝕜 := ℂ) _ p :=
        (hasFDerivAt_const z p).prodMk hasFDerivAt_snd
      have he₂ : fderiv ℂ (fun q : ℂ × ℂ => f (z,q.2)) p = _ :=
        (h₂.hol.differentiableAt.hasFDerivAt.comp p hr).fderiv
      rw [he₁,he₂] at hd
      simpa using DFunLike.congr_fun hd ((1,0) : ℂ × ℂ)
    have hq := (h₁.tangent.self_of_nhds _).mp hzero
    change fderiv ℂ T p (1,0) = -(G.Q (m p) / G.P (m p))
    rw [← neg_div,eq_div_iff h₁.regular,mul_comm]
    exact eq_neg_of_add_eq_zero_left (by simpa using hq)

end TransverseIntegral
end Levi.ConePencil
