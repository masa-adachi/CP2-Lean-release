import Levi.JetSlices
import Levi.SlopeBounds
import Levi.Bidisk
import Levi.MovingJet
import Levi.CompatibleRadius

/-!
# Local graph part of Proposition 7.1

The only data for the graph are smoothness, holomorphic plaques,
straightening of the central plaque, and a nonvanishing transverse derivative.
The bounds for the moving coefficients are obtained from compatible changes
of chart. The conclusion gives a jointly holomorphic function that agrees
with the *actual* slope on a whole smaller box.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Topology Metric
open scoped ContDiff

def graphSlope (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  deriv (fun z => f (z,p.2)) p.1

def graphJet (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) (n : ℕ) : ℂ :=
  movingJet (fun t => f (p.1,t)) (fun t => graphSlope f (p.1,t)) n p.2

def graphBox (a b : ℝ) := ball (0:ℂ) a ×ˢ ball (0:ℝ) b

structure Graph (f : ℂ × ℝ → ℂ) (a b : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  smooth : ContDiffOn ℝ ∞ f (graphBox a b)
  hol : ∀ t ∈ ball (0:ℝ) b, DifferentiableOn ℂ (fun z => f (z,t)) (ball 0 a)
  central : ∀ z ∈ ball (0:ℂ) a, f (z,0) = 0
  regular : ∀ z ∈ ball (0:ℂ) a, ∀ t ∈ ball (0:ℝ) b, deriv (fun r => f (z,r)) t ≠ 0

def extendsOn (f : ℂ × ℝ → ℂ) (G : ℂ × ℂ → ℂ) (r δ : ℝ) : Prop :=
  0 < r ∧ 0 < δ ∧ DifferentiableOn ℂ G (ball (0:ℂ) r ×ˢ ball (0:ℂ) δ) ∧
  ∀ z ∈ ball (0:ℂ) r, ∀ t ∈ ball (0:ℝ) r,
    f (z,t) ∈ ball (0:ℂ) δ ∧ G (z,f (z,t)) = graphSlope f (z,t)

namespace Graph
variable {f : ℂ × ℝ → ℂ} {a b : ℝ} (F : Graph f a b)

include F in
theorem slope_smooth : ContDiffOn ℝ ∞ (graphSlope f) (graphBox a b) := by
  have hO : IsOpen (graphBox a b) := isOpen_ball.prod isOpen_ball
  have hd := F.smooth.fderiv_of_isOpen hO (m := ∞) le_rfl
  apply (hd.clm_apply (contDiffOn_const (c := ((1:ℂ),(0:ℝ))))).congr
  rintro ⟨z,t⟩ h
  have hf := (F.smooth.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  have hc := (F.hol t h.2).differentiableAt (isOpen_ball.mem_nhds h.1)
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z)
  have he := (hf.hasFDerivAt.comp z hp).unique (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h1 : fderiv ℝ f (z,t) (1,0) = (1:ℂ) * deriv (fun w => f (w,t)) z := DFunLike.congr_fun he 1
  exact (h1.trans (one_mul _)).symm

include F in
theorem height_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, r < a ∧ r < b ∧ ∀ z ∈ ball (0:ℂ) r, ∀ t ∈ ball (0:ℝ) r, ‖f (z,t)‖ < δ := by
  have h0 : (0,0) ∈ graphBox a b := ⟨mem_ball_self F.ha,mem_ball_self F.hb⟩
  have hc := F.smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds h0)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hc.norm.tendsto.eventually_lt_const
    (show ‖f (0,0)‖ < δ by rwa [F.central _ h0.1,norm_zero]))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min F.ha F.hb) hε)
  have hrs := lt_min_iff.mp hr'
  refine ⟨r,hr,(lt_min_iff.mp hrs.1).1,(lt_min_iff.mp hrs.1).2,?_⟩
  intro z hz t ht
  apply h
  rw [Prod.dist_eq]
  exact (max_lt (mem_ball.mp hz) (mem_ball.mp ht)).trans hrs.2

include F in
theorem identify {δ C : ℝ} (hδ : 0 < δ)
    (hjet : ∀ x ∈ graphBox a b, ∀ n, ‖graphJet f x n‖ * δ^n ≤ C) :
    ∃ r > 0, r < a ∧ r < b ∧ ∀ z ∈ ball (0:ℂ) r, ∀ t ∈ ball (0:ℝ) r,
      f (z,t) ∈ ball (0:ℂ) δ ∧ HasSum (fun n => graphJet f (z,0) n * f (z,t)^n)
        (graphSlope f (z,t)) := by
  obtain ⟨r,hr,ha,hb,hs⟩ := F.height_small (show 0 < δ/4 by positivity)
  refine ⟨r,hr,ha,hb,?_⟩
  intro z hz t ht
  have hz' := ball_subset_ball ha.le hz
  have hv : MapsTo (fun y : ℝ => (z,y)) (ball 0 b) (graphBox a b) := fun _ hy => ⟨hz',hy⟩
  have hd : ContDiffOn ℝ ∞ (fun y : ℝ => (z,y)) (ball 0 b) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hf : ContDiffOn ℝ ∞ (fun y => f (z,y)) (ball (0:ℝ) b) := F.smooth.comp hd hv
  have hu : ContDiffOn ℝ ∞ (fun y => graphSlope f (z,y)) (ball (0:ℝ) b) := F.slope_smooth.comp hd hv
  have hc := hf.continuousOn_deriv_of_isOpen isOpen_ball (by simp)
  obtain ⟨V,hV⟩ := (isCompact_closedBall (0:ℝ) r).exists_bound_of_continuousOn
    (hc.mono (closedBall_subset_ball hb))
  have hd' (y : ℝ) (hy : y ∈ ball (0:ℝ) r) : ‖f (z,t) - f (z,y)‖ ≤ δ * (1/2) := by
    apply (norm_sub_le _ _).trans
    linarith [hs z hz t ht,hs z hz y hy]
  have hres := movingJet_identify isOpen_ball (convex_ball (0:ℝ) r)
    (hf.mono (ball_subset_ball hb.le)) (hu.mono (ball_subset_ball hb.le))
    (fun y hy => F.regular z hz' y (ball_subset_ball hb.le hy))
    (mem_ball_self hr) ht hδ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (fun y hy => hV y (ball_subset_closedBall hy))
    (fun y hy => hjet (z,y) ⟨hz',ball_subset_ball hb.le hy⟩) hd'
  rw [F.central z hz',sub_zero] at hres
  exact ⟨mem_ball_zero_iff.mpr (by linarith [hs z hz t ht]),hres⟩

include F in
theorem extension_of_bounds {δ C : ℝ} (hδ : 0 < δ)
    (hjet : ∀ x ∈ graphBox a b, ∀ n, ‖graphJet f x n‖ * δ^n ≤ C)
    (hh : ∀ n, DifferentiableOn ℂ (fun z => graphJet f (z,0) n) (ball 0 a)) :
    ∃ r, extendsOn f (slopeSum (fun n z => graphJet f (z,0) n)) r δ := by
  obtain ⟨r,hr,ha,_,h⟩ := F.identify hδ hjet
  refine ⟨r,hr,hδ,slopeSum_holomorphic (B := C) hδ ?_ ?_,?_⟩
  · exact fun n z hz => (hh n).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball ha.le hz))
  · exact fun n z hz => hjet (z,0) ⟨ball_subset_ball ha.le hz,mem_ball_self F.hb⟩ n
  · intro z hz t ht
    exact ⟨(h z hz t ht).1,(h z hz t ht).2.tsum_eq⟩

include F in
theorem extension {ι : Type*} [Nonempty ι] {g : ι → ℕ → ℂ → ℂ} {R : ℝ}
    (S : ProjectiveCharts ι g R)
    (H : MovingCharts ι (↥(graphBox a b)) g (fun p => graphJet f p.1)) :
    ∃ r δ, extendsOn f (slopeSum (fun n z => graphJet f (z,0) n)) r δ := by
  obtain ⟨δ,C,hδ,_,hb⟩ := MovingCharts.uniform S H
  have hh : ∀ n, DifferentiableOn ℂ (fun z => graphJet f (z,0) n) (ball 0 a) :=
    fun n => graphJet_holomorphic (f := f) (s := ball (0:ℝ) b) (U := ball (0:ℂ) a)
      isOpen_ball isOpen_ball F.smooth F.hol F.regular n (mem_ball_self F.hb)
  obtain ⟨r,hr⟩ := F.extension_of_bounds hδ (C:=C) (fun p hp n => hb ⟨p,hp⟩ n) hh
  exact ⟨r,δ,hr⟩

end Graph
end Levi.Jets
