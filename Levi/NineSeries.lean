import Levi.NineGauge
import Levi.NineJet
import Levi.LocalContactReduction

/-!
# Uniform control and recovery of the actual slope in a fixed graph

Compactness gives a bound for each order before the maximum principle.
After the majorant argument, the centered bound at every point gives the
full geometric bound on the graph jets, since the gauge is bounded away
from zero. Only order zero needs a separate estimate.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets

variable {K : Set P} {C : Patch K} {R : ℝ}

/-- The order zero term cancels against the central slope. For every higher
order, only the moving jet and the gauge vary. -/
private theorem series_continuousAt {q : X} {z : ℂ} (h : valid C R)
    (hq : q ∈ disk C) (hz : z ∈ closedBall (0:ℂ) R) (n : ℕ) :
    ContinuousAt (fun a : X × ℂ => series C.A a.1 n a.2) (q,z) := by
  by_cases hn : n = 0
  · simp only [hn,series,jets,coeff,graphJet,movingJet_zero,if_true,sub_self,zero_mul]
    exact continuousAt_const
  have hv := (h q hq z hz).1.self_of_nhds
  have hg := gauge_cont C.strong (C.reg q hq).self_of_nhds hv
  have hf := (C.A.graph.jet_smooth n).continuousOn.continuousAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds hv.1)
  have he := hf.comp (f := fun a : X × ℂ => shift a.1 a.2) (x := (q,z))
    continuous_shift.continuousAt
  simp only [series,jets,coeff,hn,if_false,sub_zero]
  exact he.mul (hg.pow n)

theorem bounded_series (h : valid C R) (n : ℕ) :
    ∃ M : ℝ, ∀ q ∈ disk C, ∀ z ∈ closedBall (0:ℂ) R, ‖series C.A q n z‖ ≤ M := by
  have hcomp : IsCompact (disk C ×ˢ closedBall (0:ℂ) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun a : X × ℂ => series C.A a.1 n a.2)
      (disk C ×ˢ closedBall (0:ℂ) R) :=
    fun _ hu => (series_continuousAt h hu.1 hu.2 n).continuousWithinAt
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  exact ⟨M, fun q hq z hz => hM (q,z) ⟨hq,hz⟩⟩

private theorem gauge_min (C : Patch K) :
    ∃ m > 0, ∀ q ∈ disk C, m ≤ ‖gauge C.A q 0‖ := by
  have hd : IsCompact (disk C) := isCompact_closedBall _ _
  have hn : (disk C).Nonempty := ⟨0,mem_closedBall_self C.hr.le⟩
  have hc : ContinuousOn (fun q => ‖gauge C.A q 0‖) (disk C) := by
    intro q hq
    have hu := (C.reg q hq).self_of_nhds
    have hv : good C.A (shift q 0) := by rwa [shift_zero]
    exact ((gauge_cont C.strong hu hv).comp (f := fun u : X => (u,(0:ℂ))) (x := q)
      (continuousAt_id.prodMk continuousAt_const)).norm.continuousWithinAt
  obtain ⟨q,hq,hmin⟩ := hd.exists_isMinOn hn hc
  exact ⟨_,norm_pos_iff.mpr (gauge_ne C.strong (C.reg q hq).self_of_nhds),fun _ hu => hmin hu⟩

/-- Remove the gauge using its uniform positive minimum. The zeroth jet,
which was subtracted before the majorant estimate, is bounded separately. -/
private theorem graphJet_estimate {r B : ℝ} (hr : 0 < r) (hb : 0 < B)
    (he : ∀ q ∈ disk C, ∀ n, ‖series C.A q n 0‖ * r^n ≤ B) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ q ∈ disk C, ∀ n, ‖graphJet C.A.f q n‖ * δ^n ≤ M := by
  obtain ⟨m,hm,hmin⟩ := gauge_min C
  have hd : IsCompact (disk C) := isCompact_closedBall _ _
  obtain ⟨L,hL⟩ := hd.exists_bound_of_continuousOn
    (C.A.graph.slope_smooth.continuousOn.mono (fun q hq => (C.reg q hq).self_of_nhds.1))
  refine ⟨m*r,L+B,mul_pos hm hr,?_⟩
  intro q hq n
  by_cases hn : n = 0
  · simp only [hn,graphJet,movingJet_zero,pow_zero,mul_one]
    exact (hL q hq).trans (le_add_of_nonneg_right hb.le)
  · have h := he q hq n
    simp only [series,jets,coeff,shift_zero,hn,if_false,sub_zero,norm_mul,norm_pow] at h
    rw [mul_pow,← mul_assoc]
    apply le_trans _ (h.trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hL q hq))))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm.le (hmin q hq) n) (norm_nonneg _)) (by positivity)

theorem extend_series {r B : ℝ} (hr : 0 < r) (hb : 0 < B)
    (he : ∀ q ∈ disk C, ∀ n, ‖series C.A q n 0‖ * r^n ≤ B) :
    ∃ u δ, extendsOn C.A.f (reconstructed C.A.f) u δ := by
  obtain ⟨δ,M,hδ,hjet⟩ := graphJet_estimate hr hb he
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (lt_min C.A.graph.ha C.A.graph.hb) C.hr)
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  have H : Graph C.A.f s s :=
    (C.A.smaller hs (lt_min_iff.mp hs₁).1 (lt_min_iff.mp hs₁).2).graph
  have hsub : graphBox s s ⊆ disk C := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    rw [disk,mem_closedBall,Prod.dist_eq]
    exact ((max_lt (mem_ball.mp hz) (mem_ball.mp ht)).trans hs₂).le
  obtain ⟨u,hu⟩ := H.extension_of_bounds hδ
    (fun q hq => hjet q (hsub hq))
    (fun n => graphJet_holomorphic isOpen_ball isOpen_ball H.smooth H.hol H.regular n (mem_ball_self hs))
  exact ⟨u,δ,hu⟩

end Levi.CP2.Nine
