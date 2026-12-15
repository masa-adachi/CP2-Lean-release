import Levi.Algebraicity
import Levi.LineGerm
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Horizontal divided differences on the bidisk

For a scalar function holomorphic on the closed bidisk, consider its
iterated divided differences in the first variable. The maximum
principle controls each iterate by a constant depending on its order.
The axial value is therefore a locally uniform limit of functions
holomorphic in the other variable. No mixed derivative is assumed.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology DiscCover

def horiz (f : D₂ → ℂ) (n : ℕ) (z : D₂) : ℂ :=
  shift (fun x => f (x,z.2)) n z.1

def axial (f : D₂ → ℂ) (n : ℕ) (y : ℂ) : ℂ := horiz f n (0,y)

variable {f : D₂ → ℂ} (hf : ∀ z : D₂, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z)

theorem horiz_step (f : D₂ → ℂ) (n : ℕ) (z : D₂) :
    z.1 * horiz f (n+1) z = horiz f n z - axial f n z.2 := by
  simpa only [horiz,axial,shift,sub_zero,smul_eq_mul] using
    sub_smul_dslope (shift (fun x => f (x,z.2)) n) 0 z.1

include hf

private theorem horiz_hol (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    DifferentiableOn ℂ (fun x => horiz f n (x,y)) (closedBall 0 1) := by
  apply shift_hol (f := fun x => f (x,y)) (n := n)
  intro x hx
  have hxy : ‖(x,y)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp hx) hy
  exact ((hf _ hxy).comp x (f := fun u : ℂ => (u,y))
    (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt

private theorem horiz_bound (n : ℕ) :
    ∃ C : ℝ, ∀ z : D₂, ‖z‖ ≤ 1 → ‖horiz f n z‖ ≤ C := by
  induction n with
  | zero =>
    have hc : ContinuousOn f (closedBall 0 1) := fun z hz =>
      (hf z (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
    exact ⟨C,fun z hz => hC z (mem_closedBall_zero_iff.mpr hz)⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C+C,?_⟩
    rintro ⟨x,y⟩ hxy
    rw [Prod.norm_def] at hxy
    obtain ⟨hx,hy⟩ := max_le_iff.mp hxy
    have hd : DiffContOnCl ℂ (fun w => horiz f (n+1) (w,y)) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ one_ne_zero]
      exact horiz_hol hf _ hy
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd _
      (z := x) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hx)
    rw [frontier_ball _ one_ne_zero]
    intro w hw
    have h := mem_sphere_zero_iff_norm.mp hw
    have hb := (norm_sub_le (horiz f n (w,y)) (axial f n y)).trans
      (add_le_add (hC (w,y) (by rw [Prod.norm_def]; exact max_le h.le hy))
        (hC (0,y) (by rw [Prod.norm_def]; exact max_le (by simp) hy)))
    rw [← horiz_step,norm_mul,show ‖(w,y).1‖ = 1 from h,one_mul] at hb
    exact hb

private theorem horiz_approaches (n : ℕ) :
    TendstoUniformlyOn (fun x y => horiz f n (x,y)) (axial f n) (𝓝[≠] 0) (ball 0 1) := by
  obtain ⟨C,hC⟩ := horiz_bound hf (n+1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun x : ℂ => ‖x‖ * C) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℂ) (x := 𝓝 (0:ℂ))).norm.mul_const C).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  filter_upwards [ht.eventually_lt_const hε,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) zero_lt_one)] with x he hx y hy
  rw [dist_comm,dist_eq_norm,← horiz_step,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC (x,y)
    (by rw [Prod.norm_def]; exact max_le (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le))
      (norm_nonneg _)) he

theorem vertical_hol (n : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    DifferentiableOn ℂ (fun y => horiz f n (x,y)) (ball 0 1) := by
  induction n generalizing x with
  | zero =>
    intro y hy
    have hxy : ‖(x,y)‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le hx (mem_ball_zero_iff.mp hy).le
    exact ((hf _ hxy).comp y (f := fun u : ℂ => (x,u))
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  | succ n ih =>
    have h₁ (w : ℂ) (hw : ‖w‖ ≤ 1) (hne : w ≠ 0) :
        DifferentiableOn ℂ (fun y => horiz f (n+1) (w,y)) (ball 0 1) := by
      apply (((ih hw).sub (ih (x := 0) (by simp))).div_const w).congr
      intro y _
      change horiz f (n+1) (w,y) = (horiz f n (w,y) - axial f n y) / w
      rw [eq_div_iff hne,mul_comm]
      exact horiz_step f n (w,y)
    by_cases hx' : x = 0
    · subst x
      apply (horiz_approaches hf (n+1)).tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0:ℂ) zero_lt_one)] with w hn hw
      exact h₁ w (mem_ball_zero_iff.mp hw).le hn
    exact h₁ x hx hx'

theorem horiz_cont (n : ℕ) : ContinuousAt (horiz f n) 0 := by
  have ha : ContinuousAt (axial f n) 0 :=
    (vertical_hol hf n (x := 0) (by simp)).continuousOn.continuousAt
      (ball_mem_nhds _ zero_lt_one)
  obtain ⟨C,hC⟩ := horiz_bound hf (n+1)
  have ht : Tendsto (fun p : D₂ => ‖p.1‖ * C) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_fst.norm.mul continuous_const :
      Continuous (fun p : D₂ => ‖p.1‖ * C)).tendsto 0)
  have hu : Tendsto (fun p : D₂ => horiz f n p - axial f n p.2) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [closedBall_mem_nhds (0:D₂) zero_lt_one] with p hp
    rw [← horiz_step,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC p (mem_closedBall_zero_iff.mp hp)) (norm_nonneg _)
  have hv : Tendsto (fun p : D₂ => axial f n p.2) (𝓝 0) (𝓝 (axial f n 0)) :=
    ha.tendsto.comp continuousAt_snd
  have h := hu.add hv
  simp only [sub_add_cancel,zero_add] at h
  exact h

end Levi.CP2.Ten
