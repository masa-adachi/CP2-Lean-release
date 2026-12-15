import Levi.GraphExtension
import Levi.FiniteTransport

/-!
# Finite Taylor contact for actual smooth graphs

We work around arbitrary points of the old graph. Compactness on a
smaller closed box provides a separate bound at every fixed order.
No growth estimate as the order increases is required at this stage.
-/

noncomputable section
namespace Levi.Jets
open Set Filter Topology Metric
open scoped ContDiff

variable {f h : ℂ × ℝ → ℂ} {a b c d : ℝ} {p : ℂ × ℝ}

theorem Graph.jet_smooth (F : Graph f a b) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x => graphJet f x n) (graphBox a b) :=
  movingJet_joint_smooth isOpen_ball isOpen_ball F.smooth F.slope_smooth F.hol
    (fun _ ht => plaqueSlope_holomorphic isOpen_ball F.hol ht) F.regular n

private theorem translate_deriv {u : ℝ → ℂ} {v : ℂ} {t s : ℝ}
    (h : HasDerivAt u v (t+s)) : HasDerivAt (fun r => u (t+r)) v s := by
  simpa only [Function.comp_def, one_smul] using
    h.scomp s ((hasDerivAt_id' s).const_add t)

/-- Construct the finite-order transport data in coordinates centered at p. -/
theorem FiniteGraph.ofMoving (F : Graph f a b) (hp : p ∈ graphBox a b) :
    ∃ G : FiniteGraph, (∀ z t, G.f z t = f (p.1 + z, p.2 + t)) ∧
      (∀ n z t, G.b n z t = graphJet f (p.1 + z, p.2 + t) n) := by
  have ho : IsOpen (graphBox a b) := isOpen_ball.prod isOpen_ball
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  have inside (z : ℂ) (hz : z ∈ ball (0:ℂ) r) (t : ℝ) (ht : t ∈ ball (0:ℝ) r) :
      (p.1 + z,p.2 + t) ∈ closedBall p r := by
    rw [mem_closedBall,Prod.dist_eq]
    simp only [dist_eq_norm,add_sub_cancel_left]
    exact max_le (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp ht).le
  obtain ⟨V,hV⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((transversePartial_smooth isOpen_ball isOpen_ball F.smooth).continuousOn.mono hr')
  choose C hC using fun n => (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((F.jet_smooth n).continuousOn.mono hr')
  refine ⟨⟨fun z t => f (p.1+z,p.2+t),fun z t => transversePartial f (p.1+z,p.2+t),
      fun n z t => graphJet f (p.1+z,p.2+t) n,r,r,V,C,hr,hr,?_,?_,?_⟩,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  · intro z hz t ht
    have hi := hr' (inside z hz t ht)
    have ht' := graphJet_transport isOpen_ball isOpen_ball F.smooth F.hol F.regular
      hi.1 _ hi.2
    exact ⟨translate_deriv ht'.1, fun n => translate_deriv (ht'.2 n)⟩
  · intro z hz t ht
    exact hV _ (inside z hz t ht)
  · intro n z hz t ht
    exact hC n _ (inside z hz t ht)

/-- Vertical displacement on the old real transversal, with the center at p. -/
def heightAt (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) (t : ℝ) := f (p.1,p.2+t) - f p

/-- Actual height and slope identities on the real overlap give contact to
all finite orders. Both the centered and the moving cases are included. -/
theorem ChartContact.ofGraphs (F : Graph f a b) (hp : p ∈ graphBox a b)
    (H : Graph h c d) {Z Y : ℂ → ℂ} {Φ : ℂ × ℂ → ℂ} {s : ℝ → ℝ}
    (hs0 : s 0 = 0) (hs : DifferentiableAt ℝ s 0)
    (hZ : Tendsto Z (𝓝 0) (𝓝 0)) (hΦ : AnalyticAt ℂ Φ (0,0))
    (height : ∀ᶠ t in 𝓝 (0:ℝ), h (Z (heightAt f p t),s t) = Y (heightAt f p t))
    (slope : ∀ᶠ t in 𝓝 (0:ℝ), graphSlope f (p.1,p.2+t) =
      Φ (heightAt f p t, graphSlope h (Z (heightAt f p t),s t))) :
    Nonempty (ChartContact (graphJet f p) (fun n z => graphJet h (z,0) n) Z Y Φ) := by
  have h0 : (0,0) ∈ graphBox c d := ⟨mem_ball_self H.ha,mem_ball_self H.hb⟩
  obtain ⟨A,hAf,hAb⟩ := FiniteGraph.ofMoving F hp
  obtain ⟨B,hBf,hBb⟩ := FiniteGraph.ofMoving H h0
  have hy0 : heightAt f p 0 = 0 := by simp [heightAt]
  have hy : HasDerivAt (heightAt f p) (deriv (fun r => f (p.1,r)) p.2) 0 := by
    have hD := (graphJet_transport isOpen_ball isOpen_ball F.smooth F.hol
      F.regular hp.1 p.2 hp.2).1
    apply HasDerivAt.sub_const
    exact translate_deriv (u := fun r => f (p.1,r)) (t := p.2) (s := 0)
      (v := deriv (fun r => f (p.1,r)) p.2) (by simpa only [add_zero] using hD)
  have hB (n : ℕ) (z : ℂ) (t : ℝ) : B.b n z t = graphJet h (z,t) n := by
    simp only [hBb,zero_add]
  refine ⟨⟨A,B,heightAt f p,s,_,hy0,hy,F.regular _ hp.1 _ hp.2,hs0,hs,hZ,hΦ,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [hB]
    exact (H.jet_smooth 0).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds h0)
  · rw [hB]
    exact graphJet_zero_center isOpen_ball H.central h0.1
  · intro j
    simp [hAb]
  · exact Eventually.of_forall fun z j => hB j z 0
  · exact Eventually.of_forall fun t => by simp [hAf,heightAt]
  · have hz := hZ.comp (show Tendsto (heightAt f p) (𝓝 0) (𝓝 0) by
      simpa only [hy0] using hy.continuousAt.tendsto)
    filter_upwards [height,hz (ball_mem_nhds _ H.ha)] with t ht hzt
    change Z (heightAt f p t) ∈ ball (0:ℂ) c at hzt
    simp only [hBf,zero_add,ht,H.central _ hzt,sub_zero]
  · filter_upwards [slope] with t ht
    simpa only [hAb,hB,add_zero,graphJet,movingJet_zero] using ht

end Levi.Jets
