import Levi.EuclideanGraph

/-!
# First derivatives in the local graph closure of the flat Laplacian

Differences of smooth approximants are small together with their
Laplacians on a fixed compact ball. An interior gradient bound makes
the derivatives uniformly Cauchy on the concentric half-ball. The
derivative of the limit is identified by local uniform convergence.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff

variable {U : Set Vec} {f g : Vec → ℝ} {u : ℕ → Vec → ℝ}

private theorem flatLap_sub {x : Vec} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    flatLap (fun y => f y - g y) x = flatLap f x - flatLap g x := by
  have hs {w : Vec → ℝ} (hw : ContDiffAt ℝ ∞ w x) (j : Fin 3) :
      ContDiffAt ℝ ∞ (w ∘ axis x j) 0 :=
    ContDiffAt.comp 0 (by rwa [axis_zero]) ((axis_analytic x j 0).contDiffAt.restrict_scalars ℝ)
  unfold flatLap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => planarLap_sub (hs hf j) (hs hg j)

private theorem gradient_cauchy_ball (h : GradientBound) {x : Vec} {r : ℝ} (hr : 0 < r)
    (hs : ∀ n, ∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ (u n) y)
    (hf : UniformCauchySeqOn u atTop (closedBall x r))
    (hg : UniformCauchySeqOn (fun n => flatLap (u n)) atTop (closedBall x r)) :
    UniformCauchySeqOn (fun n => fderiv ℝ (u n)) atTop (ball x (r/2)) := by
  obtain ⟨C,hC,hest⟩ := h (r/2) (half_pos hr)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let δ := (ε/2) / C
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hf δ hδ
  obtain ⟨M,hM⟩ := Metric.uniformCauchySeqOn_iff.mp hg δ hδ
  refine ⟨max N M,fun m hm n hn y hy => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hy' : y ∈ closedBall x r :=
    mem_closedBall.mpr ((mem_ball.mp hy).le.trans (half_le_self hr.le))
  rw [dist_eq_norm,← fderiv_sub ((hs m y hy').differentiableAt (by simp))
    ((hs n y hy').differentiableAt (by simp))]
  refine lt_of_le_of_lt (hest y (fun z => u m z - u n z) δ hδ.le ?_) ?_
  · intro z hz
    have hz' : z ∈ closedBall x r := by
      apply mem_closedBall.mpr
      have hd := (dist_triangle z y x).trans_lt (add_lt_add (mem_ball.mp hz) (mem_ball.mp hy))
      rw [add_halves] at hd
      exact hd.le
    refine ⟨(hs m z hz').sub (hs n z hz'),?_,?_⟩
    · rw [← Real.dist_eq]
      exact (hN m hm₁ n hn₁ z hz').le
    · rw [flatLap_sub (hs m z hz') (hs n z hz'),← Real.dist_eq]
      exact (hM m hm₂ n hn₂ z hz').le
  · rw [show C * δ = ε/2 from mul_div_cancel₀ _ hC.ne']
    exact half_lt_self hε

theorem graph_gradient (h : GradientBound) (ho : IsOpen U)
    (hs : ∀ n, ∀ y ∈ U, ContDiffAt ℝ ∞ (u n) y)
    (hf : TendstoLocallyUniformlyOn u f atTop U)
    (hg : TendstoLocallyUniformlyOn (fun n => flatLap (u n)) g atTop U) :
    ContDiffOn ℝ 1 f U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop U := by
  let L := fun x => limUnder atTop (fun n => fderiv ℝ (u n) x)
  have ht : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) L atTop U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
    obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    have h₁ := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hf
      _ hrU (isCompact_closedBall x r)
    have h₂ := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hg
      _ hrU (isCompact_closedBall x r)
    have hb := gradient_cauchy_ball h hr (fun n y hy => hs n y (hrU hy))
      h₁.uniformCauchySeqOn h₂.uniformCauchySeqOn
    have hl : TendstoUniformlyOn (fun n => fderiv ℝ (u n)) L atTop (ball x (r/2)) :=
      hb.tendstoUniformlyOn_of_tendsto fun y hy =>
        tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hb.cauchy_map hy))
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)),
      Metric.tendstoUniformlyOn_iff.mp hl ε hε⟩
  have hd (x) (hx : x ∈ U) : HasFDerivAt f (L x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn (f := u) ho ht
      (fun n y hy => ((hs n y hy).differentiableAt (by simp)).hasFDerivAt)
      (fun _ hy => hf.tendsto_at hy) hx
  have hl : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop U :=
    ht.congr_right (fun x hx => (hd x hx).fderiv.symm)
  refine ⟨?_,hl⟩
  change ContDiffOn ℝ (0 + 1) f U
  apply (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,
    contDiffOn_zero.mpr (hl.continuousOn ?_)⟩
  exact Eventually.of_forall fun n y hy =>
    ((hs n y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt

theorem GraphOn.c1 (H : GraphOn U f g) (h : GradientBound) (ho : IsOpen U) :
    ContDiffOn ℝ 1 f U := by
  intro x hx
  obtain ⟨V,hV,_,u,hs,hf,hg⟩ := H x hx
  have hw : IsOpen (U ∩ interior V) := ho.inter isOpen_interior
  have hwv : U ∩ interior V ⊆ V := inter_subset_right.trans interior_subset
  have ht := graph_gradient h hw (fun n y hy => hs n y (hwv hy))
    (hf.mono hwv).tendstoLocallyUniformlyOn
    (hg.mono hwv).tendstoLocallyUniformlyOn
  exact (ht.1.contDiffAt (hw.mem_nhds ⟨hx,mem_interior_iff_mem_nhds.mpr hV⟩)).contDiffWithinAt

end Levi.CP2.ConeMetric
