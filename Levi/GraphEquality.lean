import Levi.EuclideanGraph

/-!
# The smooth locus of the closed graph of the flat Laplacian

A sequence converging locally uniformly to zero cannot have Laplacians
converging locally uniformly to a continuous function that is nonzero.
Indeed, subtract a small positive multiple of squared Euclidean distance
from the approximating function, and use an interior maximum on a small
closed ball. The opposite sign follows by negation. This argument never
takes a derivative of a uniform convergence statement.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Metric Levi.Transverse
open scoped ContDiff

variable {f g : Vec → ℝ} {x : Vec}

private theorem axis_pull_smooth (hf : ContDiffAt ℝ ∞ f x) (j : Fin 3) :
    ContDiffAt ℝ ∞ (f ∘ axis x j) 0 := by
  have h : ContDiffAt ℝ ∞ f (axis x j 0) := by rwa [axis_zero]
  exact h.comp 0 ((axis_analytic x j 0).contDiffAt.restrict_scalars ℝ)

theorem flatLap_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (flatLap f) x := by
  apply ContDiffAt.sum (f := fun j y => planarLap (f ∘ axis y j) 0)
  intro j _
  have ha : ContDiffAt ℂ ∞ (fun w : Vec × ℂ => axis w.1 j w.2) (x,0) :=
    contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)
  have h : ContDiffAt ℝ ∞ f (axis x j 0) := by rwa [axis_zero]
  have h₀ : ContDiffAt ℝ ∞ (fun w : Vec × ℂ => f (axis w.1 j w.2)) (x,0) :=
    h.comp (x,0) (ha.restrict_scalars ℝ)
  have h₁ (u : ℂ) : ContDiffAt ℝ ∞
      (fun w : Vec × ℂ => fderiv ℝ (f ∘ axis w.1 j) w.2 u) (x,0) := by
    have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun w : Vec × ℂ => f ∘ axis w.1 j)) ((x,0),0) :=
      h₀.comp (f := fun a : (Vec × ℂ) × ℂ => (a.1.1,a.2)) ((x,0),0) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hs.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  have h₂ (u : ℂ) : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (fun z => fderiv ℝ (f ∘ axis y j) z u) 0 u) x :=
    ((h₁ u).fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const
      (by simp)).clm_apply contDiffAt_const
  exact (h₂ 1).add (h₂ Complex.I)

private theorem flat_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    flatLap (fun z => f z - g z) x = flatLap f x - flatLap g x := by
  unfold flatLap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    planarLap_sub (axis_pull_smooth hf j) (axis_pull_smooth hg j)

private theorem flat_scale (c : ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    flatLap (fun z => c * f z) x = c * flatLap f x := by
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => lap_const_mul c (axis_pull_smooth hf j)

private theorem flat_max (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    flatLap f x ≤ 0 := by
  apply Finset.sum_nonpos
  intro j _
  have h : IsLocalMax f (axis x j 0) := by rwa [axis_zero]
  exact planarLap_nonpos (axis_pull_smooth hf j)
    (h.comp_continuous (axis_analytic x j 0).continuousAt)

private theorem norm_le_weight (v : Vec) : ‖v‖ ^ 2 ≤ weight v := by
  have h : 0 ≤ weight v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) h]
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

private theorem defect_nonpos {V : Set Vec} (hv : V ∈ 𝓝 x) (hg : ContinuousAt g x)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ u : Vec → ℝ, ∀ y ∈ V,
      ContDiffAt ℝ ∞ u y ∧ |u y| < δ ∧ |flatLap u y - g y| < δ) : g x ≤ 0 := by
  by_contra! hpos
  let p : Vec → ℝ := fun y => weight (y - x)
  have hp (y : Vec) : ContDiffAt ℝ ∞ p y :=
    (weight_smooth _).comp y (contDiffAt_id.sub contDiffAt_const)
  have h₀ : p x = 0 := by simp [p,weight]
  obtain ⟨c,hc,hgap⟩ := exists_pos_mul_lt hpos (flatLap p x)
  rw [mul_comm] at hgap
  obtain ⟨d,hd,hsmall⟩ := exists_between (sub_pos.mpr hgap)
  have hloc : ∀ᶠ y in 𝓝 x, d < g y - c * flatLap p y :=
    (hg.sub (continuousAt_const.mul (flatLap_smooth (hp x)).continuousAt)).eventually
      (lt_mem_nhds hsmall)
  obtain ⟨r,hr,hrv⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hv hloc)
  let δ := min d (c*r^2/3)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨u,hu⟩ := ha δ hδ
  have hs (y : Vec) (hy : y ∈ closedBall x r) : ContDiffAt ℝ ∞ (fun z => u z - c*p z) y :=
    (hu y (hrv hy).1).1.sub (contDiffAt_const.mul (hp y))
  have hx := mem_closedBall_self (x := x) hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,hx⟩
    (show ContinuousOn (fun z => u z - c*p z) (closedBall x r) from
      fun z hz => (hs z hz).continuousAt.continuousWithinAt)
  obtain ⟨hvy,hgy⟩ := hrv hy
  obtain ⟨huy,huy',hΔ⟩ := hu y hvy
  have hin : y ∈ ball x r := by
    rw [mem_ball,dist_eq_norm]
    by_contra! hh
    have hrp : r^2 ≤ p y := (pow_le_pow_left₀ hr.le hh 2).trans (norm_le_weight _)
    have hxy : u x - c*p x ≤ u y - c*p y := hm hx
    rw [h₀] at hxy
    have hδ' : δ ≤ c*r^2/3 := min_le_right _ _
    linarith only [hxy,mul_le_mul_of_nonneg_left hrp hc.le,hδ',hδ,
      (abs_lt.mp (hu x (mem_of_mem_nhds hv)).2.1).1,(abs_lt.mp huy').2]
  have hm' := hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hin) ball_subset_closedBall)
  have hsign := flat_max (hs y hy) hm'
  rw [flat_sub huy (contDiffAt_const.mul (hp y)),flat_scale c (hp y)] at hsign
  have hg' : d < g y - c * flatLap p y := hgy
  have hδ' : δ ≤ d := min_le_left _ _
  linarith only [hsign,hg',hδ',(abs_lt.mp hΔ).1]

/-- On the smooth locus the limit in the graph is the classical Laplacian. -/
theorem GraphOn.eq {U : Set Vec} {f g : Vec → ℝ} (H : GraphOn U f g)
    (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hg : ContinuousOn g U)
    {x : Vec} (hx : x ∈ U) : flatLap f x = g x := by
  obtain ⟨V,hv,hvu,u,hu,ha,hb⟩ := H x hx
  have hc := (flatLap_smooth (hf x hx)).continuousAt
  have hgc := hg.continuousAt (ho.mem_nhds hx)
  have he (δ : ℝ) (hδ : 0 < δ) :
      ∃ n, ∀ y ∈ V, |f y - u n y| < δ ∧ |g y - flatLap (u n) y| < δ := by
    obtain ⟨n,hn,hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp ha δ hδ).and
      (Metric.tendstoUniformlyOn_iff.mp hb δ hδ)).exists
    exact ⟨n,fun y hy => by simpa only [Real.dist_eq] using And.intro (hn y hy) (hm y hy)⟩
  apply le_antisymm
  · apply sub_nonpos.mp
    apply defect_nonpos hv (hc.sub hgc)
    intro δ hδ
    obtain ⟨n,hn⟩ := he δ hδ
    refine ⟨fun y => f y - u n y,fun y hy => ⟨(hf y (hvu hy)).sub (hu n y hy),(hn y hy).1,?_⟩⟩
    rw [flat_sub (hf y (hvu hy)) (hu n y hy), sub_sub_sub_cancel_left]
    exact (hn y hy).2
  · apply sub_nonpos.mp
    apply defect_nonpos hv (hgc.sub hc)
    intro δ hδ
    obtain ⟨n,hn⟩ := he δ hδ
    refine ⟨fun y => u n y - f y,fun y hy => ⟨(hu n y hy).sub (hf y (hvu hy)),?_,?_⟩⟩
    · rw [abs_sub_comm]
      exact (hn y hy).1
    · rw [flat_sub (hu n y hy) (hf y (hvu hy)),sub_sub_sub_cancel_right,abs_sub_comm]
      exact (hn y hy).2

end Levi.CP2.ConeMetric
