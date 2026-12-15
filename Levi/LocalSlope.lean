import Levi.GraphExtension
import Levi.JetSubstitution
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Slope reconstruction from real overlap identities and uniqueness

At each change of center it suffices to compare the slopes on the real
hypersurface. No identity between two formal series is a hypothesis here.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Topology Metric
variable {f : ℂ × ℝ → ℂ} {a b : ℝ}

def reconstructed (f : ℂ × ℝ → ℂ) := slopeSum (fun n z => graphJet f (z,0) n)

theorem Graph.from_real_charts (F : Graph f a b)
    {ι : Type*} [Nonempty ι] {g : ι → ℕ → ℂ → ℂ} {R : ℝ}
    (S : ContactCharts ι g R)
    (H : MovingContact ι (↥(graphBox a b)) g (fun p => graphJet f p.1)) :
    ∃ r δ, extendsOn f (reconstructed f) r δ :=
  F.extension S.toProjective (H.toMoving S)

theorem Graph.eq_germ (F : Graph f a b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G H : ℂ × ℂ → E}
    (hg : ∀ᶠ p in 𝓝 0, DifferentiableAt ℂ G p)
    (hh : ∀ᶠ p in 𝓝 0, DifferentiableAt ℂ H p)
    (he : ∀ᶠ p : ℂ × ℝ in 𝓝 0, G (p.1,f p) = H (p.1,f p)) :
    G =ᶠ[𝓝 0] H := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hg.and hh)
  obtain ⟨s,hs,h'⟩ := Metric.eventually_nhds_iff.mp he
  have hp : (0,0) ∈ ball (0:ℂ) (min a (min r s)) ×ˢ ball (0:ℂ) r :=
    ⟨mem_ball_self (lt_min F.ha (lt_min hr hs)),mem_ball_self hr⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp] with ⟨z,w⟩ hz
  obtain ⟨ha,hr',hs'⟩ := (show dist z 0 < a ∧ dist z 0 < r ∧ dist z 0 < s by
    simpa only [mem_ball,lt_min_iff] using hz.1)
  have hd (y : ℂ) (hy : y ∈ ball (0:ℂ) r) :
      DifferentiableAt ℂ G (z,y) ∧ DifferentiableAt ℂ H (z,y) :=
    h (by rw [Prod.dist_eq]; exact max_lt hr' (mem_ball.mp hy))
  have hc (y : ℂ) : DifferentiableAt ℂ (fun t => (z,t)) y :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hG : DifferentiableOn ℂ (fun t => G (z,t)) (ball 0 r) :=
    fun y hy => ((hd y hy).1.comp y (hc y)).differentiableWithinAt
  have hH : DifferentiableOn ℂ (fun t => H (z,t)) (ball 0 r) :=
    fun y hy => ((hd y hy).2.comp y (hc y)).differentiableWithinAt
  refine (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hH.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_ hz.2
  have hn := F.regular z ha 0 (mem_ball_self F.hb)
  have hm := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.tendsto_nhdsNE hn
  simp only [F.central z ha] at hm
  intro hno
  obtain ⟨t,ht,ht'⟩ := ((hm.eventually hno).and
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℝ) hs))).exists
  have hdist : dist (z,t) 0 < s := by rw [Prod.dist_eq]; exact max_lt hs' ht'
  exact ht (h' hdist)

end Levi.Jets
