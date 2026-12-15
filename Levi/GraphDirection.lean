import Levi.EuclideanGraph
import Levi.ConePotential

/-!
# Differentiating a uniform limit in the graph of the flat Laplacian

On a smaller ball, the ordinary mean value theorem and uniform continuity
of the first derivatives control the difference quotients. For each
accuracy choose a common step for both limits, then a smooth approximant
whose two errors are small relative to that step. Translation invariance
of the flat Laplacian identifies the second component exactly.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.Transverse
open scoped ContDiff

private def diffQ (a : Vec) (t : ℝ) (f : Vec → ℝ) (y : Vec) :=
  t⁻¹ * (f (y + t • a) - f y)

variable {x a y : Vec} {t r ε : ℝ} {f u : Vec → ℝ}

private theorem diffQ_smooth (hy : ContDiffAt ℝ ∞ f y)
    (hz : ContDiffAt ℝ ∞ f (y + t • a)) : ContDiffAt ℝ ∞ (diffQ a t f) y :=
  contDiffAt_const.mul ((hz.comp y (contDiffAt_id.add contDiffAt_const)).sub hy)

private theorem diffQ_lap (hy : ContDiffAt ℝ ∞ f y)
    (hz : ContDiffAt ℝ ∞ f (y + t • a)) : flatLap (diffQ a t f) y = diffQ a t (flatLap f) y := by
  have hc {p : Vec} (hp : ContDiffAt ℝ ∞ f p) (j : Fin 3) :
      ContDiffAt ℝ ∞ (f ∘ axis p j) 0 := by
    apply ContDiffAt.comp 0 _ ((axis_analytic p j 0).contDiffAt.restrict_scalars ℝ)
    rwa [axis_zero]
  have he (j : Fin 3) : diffQ a t f ∘ axis y j = fun z =>
      t⁻¹ * ((f ∘ axis (y + t • a) j) z - (f ∘ axis y j) z) := by
    funext z
    simp only [Function.comp_apply,diffQ,axis]
    rw [add_right_comm y]
  have htrace (j : Fin 3) : planarLap (diffQ a t f ∘ axis y j) 0 =
      t⁻¹ * (planarLap (f ∘ axis (y + t • a) j) 0 - planarLap (f ∘ axis y j) 0) := by
    rw [he,lap_const_mul _ ((hc hz j).sub (hc hy j)), planarLap_sub (hc hz j) (hc hy j)]
  unfold diffQ flatLap
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => htrace j)

private theorem diffQ_error (ht : 0 < t)
    (h₁ : dist (f y) (u y) < ε * t / 4)
    (h₂ : dist (f (y + t • a)) (u (y + t • a)) < ε * t / 4) :
    dist (diffQ a t f y) (diffQ a t u y) < ε/2 := by
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  rw [Real.dist_eq,diffQ,diffQ,← mul_sub,← div_eq_inv_mul,abs_div,abs_of_pos ht,
    div_lt_iff₀ ht, abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

private theorem diffQ_control (hr : 0 < r) (he : 0 < ε)
    (hf : ∀ z ∈ closedBall x r, ContDiffAt ℝ 1 f z) (a : Vec) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t * ‖a‖ < δ → ∀ y ∈ ball x (r/2),
      y + t • a ∈ closedBall x r ∧ dist (along a f y) (diffQ a t f y) < ε := by
  have hc : ContinuousOn (along a f) (closedBall x r) := by
    intro z hz
    exact ((((hf z hz).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const).continuousAt).continuousWithinAt
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x r).uniformContinuousOn_of_continuous hc) ε he
  refine ⟨min (r/2) δ,lt_min (half_pos hr) hδ,?_⟩
  intro t ht hstep y hy
  let p (s : ℝ) := y + s • a
  have hy' : dist y x < r / 2 := mem_ball.mp hy
  have hy₀ : y ∈ closedBall x r := mem_closedBall.mpr (by linarith)
  have hdist (s : ℝ) (hs : s ∈ Icc 0 t) : dist y (p s) < min (r/2) δ := by
    rw [show p s = s • a + y by exact add_comm _ _,dist_add_self_right,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt hstep
  have hin (s : ℝ) (hs : s ∈ Icc 0 t) : p s ∈ closedBall x r := by
    apply mem_closedBall.mpr
    have hb := (lt_min_iff.mp (hdist s hs)).1
    rw [dist_comm] at hb
    exact (dist_triangle (p s) y x).trans (by linarith)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (f ∘ p) (along a f (p s)) s := by
    have hp : HasDerivAt p a s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const a).const_add y
    exact ((hf _ (hin s hs)).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s hp
  obtain ⟨s,hs,hq⟩ := exists_hasDerivAt_eq_slope (f ∘ p) (along a f ∘ p) ht
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  have hs' := Ioo_subset_Icc_self hs
  have heq : along a f (p s) = diffQ a t f y := by
    simpa only [Function.comp_apply,p,zero_smul,add_zero,sub_zero,diffQ,div_eq_inv_mul] using hq
  refine ⟨hin _ (right_mem_Icc.mpr ht.le),?_⟩
  rw [← heq]
  exact hbound y hy₀ _ (hin s hs') (lt_min_iff.mp (hdist _ hs')).2

private theorem graph_diffQ {g : Vec → ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall x r, ContDiffAt ℝ 1 f z)
    (hg : ∀ z ∈ closedBall x r, ContDiffAt ℝ 1 g z)
    {w : ℕ → Vec → ℝ} (hs : ∀ n, ∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ (w n) y)
    (hu : TendstoUniformlyOn w f atTop (closedBall x r))
    (hv : TendstoUniformlyOn (fun n => flatLap (w n)) g atTop (closedBall x r))
    (a : Vec) (he : 0 < ε) :
    ∃ v : Vec → ℝ, (∀ y ∈ ball x (r/2), ContDiffAt ℝ ∞ v y) ∧
      ∀ y ∈ ball x (r/2), dist (along a f y) (v y) < ε ∧ dist (along a g y) (flatLap v y) < ε := by
  obtain ⟨δ,hδ,hf'⟩ := diffQ_control hr (half_pos he) hf a
  obtain ⟨η,hη,hg'⟩ := diffQ_control hr (half_pos he) hg a
  let t := min δ η / (‖a‖ + 1)
  have ht : 0 < t := div_pos (lt_min hδ hη) (by positivity)
  have hstep : t * ‖a‖ < min δ η := by
    have h := mul_lt_mul_of_pos_left (lt_add_one ‖a‖) ht
    rwa [show t * (‖a‖ + 1) = min δ η from div_mul_cancel₀ _ (by positivity)] at h
  have hε : 0 < ε * t / 4 := by positivity
  obtain ⟨n,hn,hΔ⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu _ hε).and
    (Metric.tendstoUniformlyOn_iff.mp hv _ hε)).exists
  have hy₀ {y} (hy : y ∈ ball x (r/2)) : y ∈ closedBall x r :=
    mem_closedBall.mpr ((mem_ball.mp hy).le.trans (half_le_self hr.le))
  have h₁ := hf' t ht (lt_min_iff.mp hstep).1
  have h₂ := hg' t ht (lt_min_iff.mp hstep).2
  refine ⟨diffQ a t (w n),fun y hy =>
    diffQ_smooth (hs n y (hy₀ hy)) (hs n _ (h₁ y hy).1),?_⟩
  intro y hy
  have hz := (h₁ y hy).1
  rw [diffQ_lap (hs n y (hy₀ hy)) (hs n _ hz)]
  exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add (h₁ y hy).2
    (diffQ_error ht (hn y (hy₀ hy)) (hn _ hz))).trans_eq (add_halves ε)),
    (dist_triangle _ _ _).trans_lt ((add_lt_add (h₂ y hy).2
    (diffQ_error ht (hΔ y (hy₀ hy)) (hΔ _ hz))).trans_eq (add_halves ε))⟩

/-- The local graph of the flat Laplacian is stable under directional
differentiation when both components have continuous first derivatives. -/
theorem GraphOn.along {U : Set Vec} {f g : Vec → ℝ} (H : GraphOn U f g) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) (a : Vec) :
    GraphOn U (along a f) (along a g) := by
  intro x hx
  obtain ⟨V,hV,hU,w,hs,hu,hv⟩ := H x hx
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have hsub := hrV.trans hU
  have h (n : ℕ) := graph_diffQ (x := x) hr
    (fun _ hy => hf.contDiffAt (ho.mem_nhds (hsub hy)))
    (fun _ hy => hg.contDiffAt (ho.mem_nhds (hsub hy)))
    (fun i y hy => hs i y (hrV hy)) (hu.mono hrV) (hv.mono hrV)
    a (show 0 < 1 / ((n:ℝ) + 1) from by positivity)
  choose v hsm hbd using h
  refine ⟨ball x (r/2), ball_mem_nhds _ (half_pos hr),
    fun y hy => hsub (mem_closedBall.mpr ((mem_ball.mp hy).le.trans (half_le_self hr.le))),
    v,hsm,Metric.tendstoUniformlyOn_iff.mpr ?_,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn y hy
    exact (hbd n y hy).1.trans hn
  · intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn y hy
    exact (hbd n y hy).2.trans hn

end Levi.CP2.ConeMetric
