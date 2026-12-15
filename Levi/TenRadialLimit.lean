import Levi.NineBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated differentiation on complex lines

On a bidisk the derivative in the second variable stays jointly continuous
by Cauchy's estimate. Difference quotients converge locally uniformly in
the first variable. This supplies all iterated derivatives with holomorphic
parameter dependence without assuming a joint power series.
-/
noncomputable section
namespace Levi.CP2.Ten.Radial
open Set Filter Topology Metric

def Regular (F : ℂ → ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  ContinuousAt (fun q : ℂ × ℂ => F q.1 q.2) p ∧
    DifferentiableAt ℂ (F p.1) p.2 ∧ DifferentiableAt ℂ (fun z => F z p.2) p.1

variable {F : ℂ → ℂ → ℂ} {x t : ℂ}

theorem deriv_cont (h : ∀ᶠ p in 𝓝 (x,t), Regular F p) :
    ContinuousAt (fun p : ℂ × ℂ => deriv (F p.1) p.2) (x,t) := by
  let G : ℂ → ℂ → ℂ := fun z w => F z (t+w)
  let T : ℂ × ℂ → ℂ × ℂ := fun p => (p.1,t+p.2)
  have ht : Continuous T := by unfold T; fun_prop
  have hm : Tendsto T (𝓝 (x,0)) (𝓝 (x,t)) := by simpa [T] using ht.tendsto (x,0)
  have hG : ContinuousAt (fun p : ℂ × ℂ => deriv (G p.1) p.2) (x,0) := by
    apply Nine.deriv_continuous
    filter_upwards [hm.eventually h] with p hp
    exact ⟨hp.2.1.comp p.2 ((differentiableAt_const t).add differentiableAt_id),
      hp.1.comp (f := T) ht.continuousAt⟩
  let S : ℂ × ℂ → ℂ × ℂ := fun p => (p.1,p.2-t)
  have hs : Continuous S := by unfold S; fun_prop
  have hG' : ContinuousAt (fun p : ℂ × ℂ => deriv (G p.1) p.2) (S (x,t)) := by
    simpa only [S,sub_self] using hG
  simpa only [Function.comp_def,G,S,deriv_comp_const_add,add_sub_cancel] using
    (hG'.comp (f := S) hs.continuousAt)

private theorem variation {g : ℂ → ℂ} {c y : ℂ} {r ε : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball t r, DifferentiableAt ℂ g z ∧ ‖deriv g z - c‖ < ε)
    (hy : y ∈ ball t r) (hn : y ≠ t) :
    dist c ((g y - g t) / (y - t)) ≤ ε := by
  let u := fun z => g z - z * c
  have hu (z : ℂ) (hz : z ∈ ball t r) : HasDerivAt u (deriv g z - c) z := by
    simpa using (h z hz).1.hasDerivAt.sub ((hasDerivAt_id' z).mul_const c)
  have hm := (convex_ball t r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hu z hz).differentiableAt)
    (fun z hz => (hu z hz).deriv.symm ▸ (h z hz).2.le) (mem_ball_self hr) hy
  rw [dist_comm,dist_eq_norm,show (g y - g t) / (y - t) - c = (u y - u t) / (y - t) by
    unfold u; field_simp [sub_ne_zero.mpr hn]; ring,norm_div,div_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact hm

theorem deriv_first (h : ∀ᶠ p in 𝓝 (x,t), Regular F p) :
    DifferentiableAt ℂ (fun z => deriv (F z) t) x := by
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp h.eventually_nhds
  have hreg (z : ℂ) (hz : z ∈ ball x r) (w : ℂ) (hw : w ∈ ball t r) :
      ∀ᶠ p in 𝓝 (z,w), Regular F p := hR (by rw [Prod.dist_eq]; exact max_lt hz hw)
  let Q := fun w z => (F z w - F z t) / (w - t)
  have hQ : ∀ᶠ w in 𝓝[≠] t, DifferentiableOn ℂ (Q w) (ball x r) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr)] with w hw z hz
    exact (((hreg z hz w hw).self_of_nhds.2.2.sub
      (hreg z hz t (mem_ball_self hr)).self_of_nhds.2.2).div_const _).differentiableWithinAt
  have hu : TendstoLocallyUniformlyOn Q (fun z => deriv (F z) t) (𝓝[≠] t) (ball x r) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z hz
    have hd := deriv_cont (hreg z hz t (mem_ball_self hr))
    have hc : ContinuousAt (fun p : ℂ × ℂ => deriv (F p.1) p.2 - deriv (F p.1) t) (z,t) :=
      hd.sub (hd.comp (x := (z,t)) (f := fun p : ℂ × ℂ => (p.1,t))
        (continuousAt_fst.prodMk continuousAt_const))
    obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp ((hreg z hz t (mem_ball_self hr)).and
      (hc.norm.tendsto.eventually_lt_const (by simpa using half_pos hε :
        ‖deriv (F z) t - deriv (F z) t‖ < ε/2)))
    refine ⟨ball z δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ),?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)]
      with w hne hw y hy
    refine lt_of_le_of_lt (variation (g := F y) hδ ?_ hw hne) (half_lt_self hε)
    intro a ha
    have hh := H (show dist (y,a) (z,t) < δ by rw [Prod.dist_eq]; exact max_lt hy ha)
    exact ⟨hh.1.2.1,hh.2⟩
  exact (hu.differentiableOn hQ isOpen_ball).differentiableAt (ball_mem_nhds _ hr)

theorem deriv_regular (h : ∀ᶠ p in 𝓝 (x,t), Regular F p) :
    Regular (fun z => deriv (F z)) (x,t) := by
  refine ⟨deriv_cont h,?_,deriv_first h⟩
  have hd : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (F x) w :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually h).mono fun _ h' => h'.2.1
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hd
  have ha : DifferentiableOn ℂ (F x) (ball t r) :=
    fun _ hw => (hR hw).differentiableWithinAt
  exact (ha.deriv isOpen_ball).differentiableAt (ball_mem_nhds t hr)

theorem iterated_regular (h : ∀ᶠ p in 𝓝 (x,t), Regular F p) (n : ℕ) :
    ∀ᶠ p in 𝓝 (x,t), Regular (fun z => iteratedDeriv n (F z)) p := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    filter_upwards [ih.eventually_nhds] with p hp
    exact deriv_regular (x := p.1) (t := p.2) hp

end Levi.CP2.Ten.Radial
