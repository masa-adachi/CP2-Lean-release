import Levi.PencilDensity

/-!
# Intrinsic distance to the boundary in Section 2

A closest boundary point gives one bound for the straightened height.
Projection to the real axis in the straightening chart gives the other.
Both secants have the same limiting dilation, so the product of the
density and Euclidean boundary distance tends to one half.
-/

noncomputable section
namespace Levi.ConePencil.FiberSolution
open Set Filter Topology Metric Complex
variable {D : Set ℂ} {p : ℂ} {s : ℂ → ℂ}

private theorem strict (hs : AnalyticAt ℂ s p) : HasStrictDerivAt s (deriv s p) p :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (hs.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
    hs.deriv.continuousAt

/-- The moving secant with both ends converging to the same point. -/
private theorem secant {a : ℂ → ℂ} (hs : AnalyticAt ℂ s p)
    (ht : Tendsto a (𝓝[D] p) (𝓝 p)) (hn : ∀ᶠ z in 𝓝[D] p, z ≠ a z) :
    Tendsto (fun z => (s z - s (a z)) / (z - a z)) (𝓝[D] p) (𝓝 (deriv s p)) := by
  have ho := (strict hs).hasStrictFDerivAt.isLittleO
  have h := ho.tendsto_div_nhds_zero.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht)
  have he : Tendsto (fun z => (s z - s (a z) - (z - a z) * deriv s p) / (z - a z))
      (𝓝[D] p) (𝓝 0) := h
  rw [← tendsto_sub_nhds_zero_iff]
  apply he.congr'
  filter_upwards [hn] with z hz
  rw [sub_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]

/-- Project a nearby interior point onto the real line of the coordinate s,
and return the projection to the original chart. -/
private theorem projection (ho : IsOpen D) (hp : p ∈ frontier D)
    (hs : AnalyticAt ℂ s p) (hn : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0) :
    ∃ a : ℂ → ℂ, Tendsto a (𝓝[D] p) (𝓝 p) ∧
      ∀ᶠ z in 𝓝[D] p, z ≠ a z ∧ a z ∈ frontier D ∧ s (a z) = ((s z).re : ℂ) := by
  have hi := (strict hs).hasStrictFDerivAt_equiv hn
  let b := (strict hs).localInverse s (deriv s p) p hn
  have hb : AnalyticAt ℂ b (s p) :=
    (hi.toPartialHomeomorph s).analyticAt_symm' hi.mem_toPartialHomeomorph_source hs
      hi.hasFDerivAt.fderiv
  have hbp : b (s p) = p := hi.localInverse_apply_image
  have hir : ∀ᶠ y in 𝓝 (s p), s (b y) = y := hi.eventually_right_inverse
  let a := fun z => b ((s z).re)
  have ht : Tendsto (fun z => ((s z).re : ℂ)) (𝓝[D] p) (𝓝 (s p)) := by
    have hr : ((s p).re : ℂ) = s p := Complex.ext rfl (he.self_of_nhds.mp hp).symm
    have h := continuous_ofReal.continuousAt.tendsto.comp
      (continuous_re.continuousAt.tendsto.comp hs.continuousAt.tendsto)
    rw [hr] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ha : Tendsto a (𝓝[D] p) (𝓝 p) := by
    have H := hb.continuousAt.tendsto.comp ht
    rw [hbp] at H
    exact H
  refine ⟨a,ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha.eventually he,ht.eventually hir] with z hz he' hir'
  have ha' : a z ∈ frontier D := he'.mpr (by unfold a; rw [hir']; simp)
  exact ⟨fun h => (ho.frontier_eq ▸ ha' : a z ∈ closure D \ D).2 (h ▸ hz),ha',hir'⟩

theorem distance_ratio (ho : IsOpen D) (hp : p ∈ frontier D)
    (hs : AnalyticAt ℂ s p) (hn : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0) :
    Tendsto (fun w => height (s w) / infDist w Dᶜ) (𝓝[D] p) (𝓝 ‖deriv s p‖) := by
  have hp' : p ∈ Dᶜ := (ho.frontier_eq ▸ hp : p ∈ closure D \ D).2
  have hd : D ≠ univ := nonempty_compl.mp ⟨p,hp'⟩
  choose! q hq hqd using fun w (hw : w ∈ D) => exists_mem_frontier_infDist_compl_eq_dist hw hd
  have hqt : Tendsto q (𝓝[D] p) (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds p (half_pos hε))] with w hw hx
    have h₁ : dist w p < ε/2 := mem_ball.mp hx
    have h₂ : dist (q w) w < ε/2 := by
      rw [dist_comm,← hqd w hw]
      exact (infDist_le_dist_of_mem hp').trans_lt h₁
    exact (dist_triangle _ w _).trans_lt ((add_lt_add h₂ h₁).trans_eq (add_halves ε))
  have hqn : ∀ᶠ w in 𝓝[D] p, w ≠ q w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => (ho.frontier_eq ▸ hq w hw : q w ∈ closure D \ D).2 (h ▸ hw)
  obtain ⟨a,ha,hb⟩ := projection ho hp hs hn he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (secant hs ha (hb.mono fun _ h => h.1)).norm (secant hs hqt hqn).norm
  · filter_upwards [hb,self_mem_nhdsWithin] with w hw hd'
    obtain ⟨h₁,h₂,h₃⟩ := hw
    have h₄ : a w ∈ Dᶜ := (ho.frontier_eq ▸ h₂ : a w ∈ closure D \ D).2
    have hi : 0 < infDist w Dᶜ := (ho.isClosed_compl.not_mem_iff_infDist_pos
      ⟨p,hp'⟩).mp (not_not.mpr hd')
    have hdist : ‖s w - s (a w)‖ = height (s w) := by
      rw [h₃,show s w - ((s w).re : ℂ) = (s w).im * I from by apply Complex.ext <;> simp]
      simp [height]
    rw [norm_div,hdist,← dist_eq_norm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hi (infDist_le_dist_of_mem h₄)
  · filter_upwards [hqt.eventually he,self_mem_nhdsWithin] with w hw hd'
    rw [norm_div,← dist_eq_norm,hqd w hd']
    apply div_le_div_of_nonneg_right _ dist_nonneg
    simpa [height,hw.mp (hq _ hd')] using abs_im_le_norm (s w - s (q w))

variable {P : ℂ → ℂ} {H : ℂ → ℝ}

/-- Sharp boundary asymptotic in the original Euclidean coordinate. -/
theorem distance_limit (h : FiberSolution D P H) (ho : IsOpen D) (hs : StraightBoundary D)
    (ha : ∀ p ∈ frontier D, AnalyticAt ℂ P p) (hn : ∀ p ∈ frontier D, P p ≠ 0)
    (p : ℂ) (hp : p ∈ frontier D) :
    Tendsto (fun w => infDist w Dᶜ * fiberDensity P H w) (𝓝[D] p) (𝓝 (1/2)) := by
  obtain ⟨s,hs,hd,he⟩ := hs p hp
  have ht := h.asymptotic ho hp (ha _ hp).continuousAt (hn _ hp) hs hd he
  have hr := distance_ratio ho hp hs hd he
  have h₁ := (hs.deriv.continuousAt.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := D))
  have hn' := norm_ne_zero_iff.mpr hd
  have h₂ := ((ht.mul h₁).div hr hn').div_const 2
  rw [one_mul,div_self hn'] at h₂
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (hs.deriv.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds] with w hw hw' h₃
  have hy : height (s w) ≠ 0 := (abs_pos.mpr (show (s w).im ≠ 0 from fun h =>
    (ho.frontier_eq ▸ hw'.mpr h : w ∈ closure D \ D).2 hw)).ne'
  have hu := norm_ne_zero_iff.mpr h₃
  simp only [Pi.mul_apply,Pi.div_apply,div_div_eq_mul_div]
  field_simp
  ring

/-- Bounded difference of the logarithmic density and the logarithm
of the reciprocal boundary distance. -/
theorem distance (h : FiberSolution D P H) (ho : IsOpen D) (hs : StraightBoundary D)
    (ha : ∀ p ∈ frontier D, AnalyticAt ℂ P p) (hn : ∀ p ∈ frontier D, P p ≠ 0)
    (p : ℂ) (hp : p ∈ frontier D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[D] p,
      |Real.log (infDist w Dᶜ) + Real.log (fiberDensity P H w)| ≤ C := by
  have ht := h.distance_limit ho hs ha hn p hp
  have hx : 0 < (1:ℝ)/2 := by norm_num
  refine ⟨|Real.log (1/2)|+1,by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hx),(ht.log hx.ne').abs.eventually
    (gt_mem_nhds (show |Real.log (1/2)| < |Real.log (1/2)|+1 by linarith))] with w hw hu
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hw.ne'
  rw [← Real.log_mul h₁ h₂]
  exact hu.le

end Levi.ConePencil.FiberSolution
