import Levi.StraightDefs

/-! # From continuous paths to the complex time derivative -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

open scoped unitInterval
variable {x e : PlanePair} {G : PlanePair → Paths} {f : PlanePair → PlanePair}

def finish (G : PlanePair → Paths) (z : PlanePair) : PlanePair := G z 1

theorem finish_analytic {z : PlanePair} (ha : AnalyticAt ℂ G z) : AnalyticAt ℂ (finish G) z :=
  ((ContinuousMap.evalCLM ℂ (1 : I) : Paths →L[ℂ] PlanePair).analyticAt _).comp ha

def shorten (z : PlanePair) (s : ℝ) : PlanePair := (s • z.1,z.2)

theorem shorten_one (z : PlanePair) : shorten z 1 = z := by simp [shorten]

theorem time_deriv {z : PlanePair} (ha : AnalyticAt ℂ G z) :
    HasDerivAt (fun s : ℝ => finish G (shorten z s)) (z.1 • fderiv ℂ (finish G) z (1,0)) 1 := by
  have hs : HasDerivAt (shorten z) (z.1,0) 1 := by
    simpa only [one_smul] using (((hasDerivAt_id' (1:ℝ)).smul_const z.1).prodMk
      (hasDerivAt_const (1:ℝ) z.2))
  have h := ((finish_analytic ha).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  rw [← shorten_one z] at h
  have h' := h.comp_hasDerivAt 1 hs
  rw [shorten_one] at h'
  change HasDerivAt _ (fderiv ℂ (finish G) z (z.1,0)) 1 at h'
  rw [show (z.1,(0 : ℂ)) = z.1 • ((1,0) : PlanePair) by simp,map_smul] at h'
  exact h'

theorem endpoint_deriv {z : PlanePair} (ha : AnalyticAt ℂ G z)
    (hd : HasDerivWithinAt (fun t => G z (projIcc (0:ℝ) 1 zero_le_one t))
      (z.1 • f (finish G z)) (Icc 0 1) 1)
    (he : ∀ᶠ s in 𝓝 (1 : I), finish G (shorten z s.val) = G z s) (hz : z.1 ≠ 0) :
    fderiv ℂ (finish G) z (1,0) = f (finish G z) := by
  have hp : Tendsto (projIcc (0:ℝ) 1 zero_le_one) (𝓝[Icc 0 1] 1) (𝓝 (1:I)) := by
    have hc : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
    have hp := hc.continuousAt (x := (1:ℝ))
    rw [ContinuousAt,projIcc_right] at hp
    exact hp.mono_left nhdsWithin_le_nhds
  have heq : (fun s : ℝ => finish G (shorten z s)) =ᶠ[𝓝[Icc 0 1] 1]
      fun t => G z (projIcc (0:ℝ) 1 zero_le_one t) := by
    filter_upwards [hp.eventually he,eventually_mem_nhdsWithin] with s h hs
    rw [projIcc_of_mem zero_le_one hs] at h ⊢
    exact h
  have h₀ := hd.congr_of_eventuallyEq_of_mem heq (right_mem_Icc.mpr zero_le_one)
  have hu := uniqueDiffOn_Icc_zero_one (1:ℝ) (right_mem_Icc.mpr zero_le_one)
  exact smul_right_injective _ hz (((time_deriv ha).hasDerivWithinAt.derivWithin hu).symm.trans
    (h₀.derivWithin hu))

theorem fill_time {H Q : PlanePair → PlanePair} (z : PlanePair)
    (hh : ContinuousAt H z) (hq : ContinuousAt Q z)
    (he : ∀ᶠ w in 𝓝 z, w.1 ≠ 0 → H w = Q w) : H z = Q z := by
  by_cases hz : z.1 = 0
  · let g := fun t : ℂ => (t,z.2)
    have hg : Tendsto g (𝓝[≠] 0) (𝓝 z) := by
      have hc : Continuous g := continuous_id.prodMk continuous_const
      have heq : g 0 = z := Prod.ext hz.symm rfl
      simpa only [heq] using (hc.continuousAt.tendsto (x := (0:ℂ))).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    apply tendsto_nhds_unique_of_eventuallyEq (hh.tendsto.comp hg) (hq.tendsto.comp hg)
    filter_upwards [hg.eventually he,eventually_mem_nhdsWithin] with t h ht
    exact h ht
  · exact he.self_of_nhds hz

end Levi.CP2.Bundle
