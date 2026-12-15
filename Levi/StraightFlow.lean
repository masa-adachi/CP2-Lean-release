import Levi.StraightTime
import Levi.StraightIntegral
import Levi.StraightImplicit
import Levi.StraightPolynomial

/-! # The local complex flow from an analytic path equation -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

open scoped unitInterval
variable {x e : PlanePair} {G : PlanePair → Paths} {f : PlanePair → PlanePair}

private theorem rescaled (hf : Continuous f) {z : PlanePair} {u : Paths}
    (hu : u = flatPath (x + z.2 • e) + z.1 • prim (pathField f hf u)) (s : I) :
    dilate s u = flatPath (x + (shorten z s.val).2 • e) +
      (shorten z s.val).1 • prim (pathField f hf (dilate s u)) := by
  have he : pathField f hf (dilate s u) = dilate s (pathField f hf u) := rfl
  have h : dilate s u = flatPath (x + z.2 • e) + z.1 • dilate s (prim (pathField f hf u)) := by
    ext1 t
    exact congrArg (fun a : Paths => a (s*t)) hu
  rw [he,h,prim_dilate,smul_smul,mul_comm]
  simp only [shorten,Complex.real_smul]

private theorem endpoint_real (hf : Continuous f) {z : PlanePair}
    (h : G z = flatPath (x + z.2 • e) + z.1 • prim (pathField f hf (G z))) :
    HasDerivWithinAt (fun t => G z (projIcc (0:ℝ) 1 zero_le_one t))
      (z.1 • f (finish G z)) (Icc 0 1) 1 := by
  have hd := ((prim_deriv (pathField f hf (G z)) 1).const_smul z.1).const_add (x + z.2 • e)
  exact hd.congr_of_eventuallyEq_of_mem
    (Eventually.of_forall fun t => congrArg
      (fun a : Paths => a (projIcc (0:ℝ) 1 zero_le_one t)) h) (right_mem_Icc.mpr zero_le_one)

theorem analytic_flow (hf : Continuous f) (x e : PlanePair)
    (ha : AnalyticAt ℂ (pathField f hf) (flatPath x)) : FlowAt f x e := by
  let V := prim ∘ pathField f hf
  have hV : AnalyticAt ℂ V (flatPath x) := (prim.analyticAt _).comp ha
  obtain ⟨G,hG,hs,hu⟩ := implicit_paths V x e hV
  have h0 : G 0 = flatPath x := by
    refine hs.self_of_nhds.trans ?_
    simp only [Prod.fst_zero,Prod.snd_zero,zero_smul ℂ e,add_zero]
    exact add_eq_left.mpr (zero_smul ℂ (V (G 0)))
  have hA := finish_analytic hG
  refine ⟨finish G,hA,?_,?_⟩
  · have ht : Tendsto (fun t : ℂ => ((0:ℂ),t)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hs] with t h
    have he : G (0,t) = flatPath (x + t • e) := by
      exact h.trans (add_eq_left.mpr (zero_smul ℂ (V (G (0,t)))))
    exact congrArg (fun a : Paths => a 1) he
  have ht : Tendsto (fun z : PlanePair => (z,G z)) (𝓝 0) (𝓝 ((0:PlanePair),flatPath x)) := by
    rw [← h0]
    exact continuousAt_id.prodMk_nhds hG.continuousAt
  have hgood : ∀ᶠ z in 𝓝 (0 : PlanePair), z.1 ≠ 0 → fderiv ℂ (finish G) z (1,0) = f (finish G z) := by
    filter_upwards [hG.eventually_analyticAt,hs,ht.eventually hu.eventually_nhds] with z hg hz huniq hn
    apply endpoint_deriv hg (endpoint_real hf hz) _ hn
    have hlim : Tendsto (fun s : I => (shorten z s.val,dilate s (G z))) (𝓝 1) (𝓝 (z,G z)) := by
      have h₁ : Continuous (fun s : I => shorten z s.val) :=
        (continuous_subtype_val.smul continuous_const).prodMk continuous_const
      have h₂ := (h₁.prodMk (dilate_cont (G z))).continuousAt (x := (1:I))
      simpa only [ContinuousAt,show (↑(1:I) : ℝ) = 1 from rfl,shorten_one,dilate_one] using h₂
    filter_upwards [hlim.eventually huniq] with s h
    have hd : dilate s (G z) = G (shorten z s.val) := h (rescaled hf hz s)
    rw [finish,← hd,dilate_apply,mul_one]
  filter_upwards [hA.eventually_analyticAt,hgood.eventually_nhds] with z ha' he
  have hc : ContinuousAt (fun y => fderiv ℂ (finish G) y (1,0)) z :=
    ((ha'.fderiv.contDiffAt (n := ∞)).clm_apply contDiffAt_const).continuousAt
  exact fill_time z hc (hf.continuousAt.comp ha'.continuousAt) he

theorem affine_flow {d : ℕ} (F : Form d) (i : Fin 3) (x e : PlanePair) :
    FlowAt (vector F i) x e :=
  analytic_flow (vector_cont F i) x e (pathField_analytic F i _)

end Levi.CP2.Bundle
