import Levi.NineJetTransport
import Levi.JetSubstitution

/-!
# Formal overlap identities from normalized graph coefficients

The old and new graphs may both have nonzero slope at the chosen
parameters. Subtract the slope of the new central plaque and apply
the projective change of height to the finite transport formula.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Topology Metric

variable {f F : ℂ × ℝ → ℂ} {a b A B : ℝ} {p q : ℂ × ℝ}
    {h Z Y : ℂ → ℂ} {c l : ℂ} {s : ℝ → ℝ} {Φ : ℂ × ℂ → ℂ}

theorem ChartContact.ofScaled (hf : Graph f a b) (hq : q ∈ graphBox a b)
    (hF : Graph F A B) (hp : p ∈ graphBox A B) (hc : c ≠ 0)
    (hh : ContinuousAt h 0) (hn : h 0 ≠ 0)
    (hs0 : s 0 = 0) (hs : DifferentiableAt ℝ s 0)
    (hz : Tendsto Z (𝓝 0) (𝓝 0)) (hΦ : AnalyticAt ℂ Φ (0,0))
    (height : ∀ᶠ t in 𝓝 (0:ℝ), let y := heightAt f q t / c;
      F (p.1+Z y,p.2+s t) - F (p.1+Z y,p.2) = Y y * h (Z y))
    (slope : ∀ᶠ t in 𝓝 (0:ℝ), let y := heightAt f q t / c;
      graphSlope f (q.1,q.2+t) - l =
        Φ (y, graphSlope F (p.1+Z y,p.2+s t) - graphSlope F (p.1+Z y,p.2))) :
    Nonempty (ChartContact
      (fun j => (graphJet f q j - if j = 0 then l else 0) * c ^ j)
      (fun j z => (graphJet F (p.1+z,p.2) j -
        if j = 0 then graphSlope F (p.1+z,p.2) else 0) * h z ^ j) Z Y Φ) := by
  let k : ℂ → ℂ := fun z => graphSlope F (p.1+z,p.2)
  have hu : ContinuousAt (graphSlope F) p :=
    hF.slope_smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)
  have hk : ContinuousAt k 0 := by
    have he : ContinuousAt (graphSlope F) (p.1 + 0,p.2) := by simpa using hu
    exact he.comp (f := fun z : ℂ => (p.1+z,p.2)) (x := 0) (by fun_prop)
  obtain ⟨G,hGf,hGb⟩ := FiniteGraph.ofScaledMoving hf hq (h := fun _ => c)
    continuousAt_const hc (l := fun _ => l) continuousAt_const
  obtain ⟨H,hHf,hHb⟩ := FiniteGraph.ofScaledMoving hF hp hh hn hk
  let y : ℝ → ℂ := fun t => heightAt f q t / c
  have hy0 : y 0 = 0 := by simp [y,heightAt]
  have hy : HasDerivAt y (deriv (fun r => f (q.1,r)) q.2 / c) 0 := by
    have hD := (graphJet_transport isOpen_ball isOpen_ball hf.smooth hf.hol
      hf.regular hq.1 q.2 hq.2).1
    have he : HasDerivAt (fun r => f (q.1,r)) (deriv (fun r => f (q.1,r)) q.2)
        (q.2+0) := by simpa using hD
    apply HasDerivAt.div_const
    apply HasDerivAt.sub_const
    simpa only [Function.comp_def,one_smul] using he.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add q.2)
  have hzero (z : ℂ) (t : ℝ) : H.b 0 z t = graphSlope F (p.1+z,p.2+t) - k z := by
    simp only [hHb,graphJet,movingJet_zero,if_true,pow_zero,mul_one]
  refine ⟨⟨G,H,y,s,_,hy0,hy,div_ne_zero (hf.regular _ hq.1 _ hq.2) hc,hs0,hs,hz,hΦ,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [hzero]
    have h1 : ContinuousAt (graphSlope F) (p.1 + (0:ℂ),p.2 + (0:ℝ)) := by simpa using hu
    apply ContinuousAt.sub
    · exact h1.comp (f := fun u : ℂ × ℝ => (p.1+u.1,p.2+u.2)) (x := (0,0)) (by fun_prop)
    · exact hk.comp (f := Prod.fst) (x := (0,(0:ℝ))) continuousAt_fst
  · simp only [hzero,k,add_zero,sub_self]
  · intro j
    simp only [hGb,add_zero]
  · exact Eventually.of_forall fun z j => by simp only [hHb,k,add_zero]
  · exact Eventually.of_forall fun t => by simp only [hGf,y,heightAt,add_zero,sub_div]
  · have ht := hz.comp (show Tendsto y (𝓝 0) (𝓝 0) by
      simpa only [hy0] using hy.continuousAt.tendsto)
    filter_upwards [height,ht.eventually (hh.eventually_ne hn)] with t hheight hne
    change F (p.1+Z (y t),p.2+s t) - F (p.1+Z (y t),p.2) = Y (y t) * h (Z (y t)) at hheight
    change h (Z (y t)) ≠ 0 at hne
    simp only [hHf,add_zero,← sub_div,hheight,mul_div_cancel_right₀ _ hne]
  · filter_upwards [slope] with t ht
    simp only [hGb,graphJet,movingJet_zero,add_zero,if_true,pow_zero,mul_one,hzero,k]
    exact ht

end Levi.Jets
