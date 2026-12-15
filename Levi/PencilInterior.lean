import Levi.PencilCompact
import Levi.PencilSurvival

/-!
# Uniform interior bounds at a singular parameter

On disks avoiding zeros of the vertical coefficient we compare the
reduced logarithm with the complete disk metric. The maximum principle
then gives the same upper control inside a circle surrounding a cluster
of roots. The circles are chosen in the limiting component and need not
separate roots on any approaching fiber.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Metric Topology Levi.Transverse
open scoped ContDiff RealInnerProductSpace

section Disk
variable {u : ℂ → ℝ} {P : ℂ → ℂ} {c : ℂ} {r m : ℝ}

private theorem denominator_second (v w : ℂ) (hn : r^2 - ‖w-c‖^2 ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => Real.log (r^2 - ‖z-c‖^2)) y v) w v =
      -2 * (r^2 - ‖w-c‖^2)⁻¹ * ‖v‖^2 - 4 * ((r^2 - ‖w-c‖^2)^2)⁻¹ * ⟪w-c,v⟫^2 := by
  have ha (x : ℂ) : HasFDerivAt (fun z => z-c) (ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have h0 := (ha w).norm_sq.const_sub (r^2)
  have he : (fun y => fderiv ℝ (fun z => Real.log (r^2 - ‖z-c‖^2)) y v) =ᶠ[𝓝 w]
      (fun y => (r^2 - ‖y-c‖^2)⁻¹ * (-(2 * ⟪y-c,v⟫))) := by
    filter_upwards [h0.continuousAt.eventually_ne hn] with y hy
    rw [(((ha y).norm_sq.const_sub (r^2)).log hy).fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,two_smul,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply,ContinuousLinearMap.id_apply,two_mul]
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt w h0
  have h1 := (((ha w).inner ℝ (hasFDerivAt_const v w)).const_mul 2).neg
  have hh := hi.mul h1
  rw [he.fderiv_eq]
  simp only [Function.comp_def] at hh
  rw [hh.fderiv]
  simp [fderivInnerCLM_apply, real_inner_self_eq_norm_sq, two_smul]
  ring

private theorem denominator_lap {w : ℂ} (hn : r^2 - ‖w-c‖^2 ≠ 0) :
    planarLap (fun z => Real.log (r^2 - ‖z-c‖^2)) w =
      -(4 * (r / (r^2 - ‖w-c‖^2))^2) := by
  have hr : ⟪w-c,(1:ℂ)⟫ = (w-c).re := by
    change ((1:ℂ) * (starRingEnd ℂ) (w-c)).re = _
    simp
  have hi : ⟪w-c,Complex.I⟫ = (w-c).im := by
    change (Complex.I * (starRingEnd ℂ) (w-c)).re = _
    simp
    ring
  unfold planarLap
  rw [denominator_second _ _ hn, denominator_second _ _ hn, hr,hi,norm_one,Complex.norm_I]
  have hs : ‖w-c‖^2 = (w-c).re^2 + (w-c).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hs] at hn ⊢
  field_simp only [hn]
  ring

/-- The complete disk metric divided by a lower bound m for the
coefficient P. -/
def diskUpper (c : ℂ) (r m : ℝ) (w : ℂ) :=
  Real.log (r/m) - Real.log (r^2 - ‖w-c‖^2)

private theorem gap_pos {w : ℂ} (hw : w ∈ ball c r) :
    0 < r^2 - ‖w-c‖^2 := by
  rw [mem_ball,dist_eq_norm] at hw
  exact sub_pos.mpr (pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num))

private theorem diskUpper_smooth {w : ℂ} (hw : w ∈ ball c r) :
    ContDiffAt ℝ ∞ (diskUpper c r m) w :=
  contDiffAt_const.sub ((contDiffAt_const.sub
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ)).log (gap_pos hw).ne')

theorem disk_upper_compare (hr : 0 < r) (hm : 0 < m)
    (hp : ∀ z ∈ ball c r, m ≤ ‖P z‖)
    (hu : ∀ z ∈ closedBall c r, ContDiffAt ℝ ∞ u z)
    (he : ∀ z ∈ ball c r, planarLap u z = 4 * ‖P z‖^2 * Real.exp (2 * u z)) :
    ∀ z ∈ ball c r, u z ≤ diskUpper c r m z := by
  apply cone_compare isOpen_ball isBounded_ball
    (fun z hz => hu z (ball_subset_closedBall hz)) (fun _ hz => diskUpper_smooth hz)
    (fun z hz => (he z hz).ge)
  · intro z hz
    have hg := gap_pos hz
    have hq : ContDiffAt ℝ ∞ (fun v => Real.log (r^2 - ‖v-c‖^2)) z :=
      (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ)).log hg.ne'
    have hzero : planarLap (fun _ => Real.log (r/m)) z = 0 := by simp [planarLap]
    unfold diskUpper
    rw [planarLap_sub contDiffAt_const hq, hzero, denominator_lap hg.ne',zero_sub,neg_neg,
      two_mul, Real.exp_add, Real.exp_sub, Real.exp_log (div_pos hr hm), Real.exp_log hg]
    calc
      _ = 4 * m^2 * (r/m/(r^2 - ‖z-c‖^2) * (r/m/(r^2 - ‖z-c‖^2))) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hm.le (hp z hz) 2) (by norm_num)) (by positivity)
  · intro p hp' δ hδ
    have hs := frontier_ball_subset_sphere hp'
    have h0 : r^2 - ‖p-c‖^2 = 0 := by
      have hh := mem_sphere.mp hs
      rw [dist_eq_norm] at hh
      rw [hh,sub_self]
    have hlim : Tendsto (fun v => r^2 - ‖v-c‖^2) (𝓝[ball c r] p) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, (eventually_mem_nhdsWithin).mono fun _ hv => gap_pos hv⟩
      simpa only [h0] using (show Continuous (fun v : ℂ => r^2 - ‖v-c‖^2)
        by fun_prop).continuousWithinAt (x := p) (s := ball c r) |>.tendsto
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hlim
    have hpoint := (hu p (sphere_subset_closedBall hs)).continuousAt.continuousWithinAt
      (s := ball c r)
    filter_upwards [hpoint.eventually (gt_mem_nhds (lt_add_one (u p))),
      hlog.eventually (eventually_le_atBot (Real.log (r/m) - (u p + 1)))] with z hz hz'
    change Real.log (r^2 - ‖z-c‖^2) ≤ _ at hz'
    unfold diskUpper
    linarith

theorem maximum_from_circle {M : ℝ} (hu : ∀ z ∈ closedBall c r, ContDiffAt ℝ ∞ u z)
    (he : ∀ z ∈ ball c r, 0 ≤ planarLap u z)
    (hs : ∀ z ∈ sphere c r, u z ≤ M) : ∀ z ∈ ball c r, u z ≤ M := by
  have hf (z : ℂ) (hz : z ∈ closedBall c r) :
      ContDiffAt ℝ ∞ (fun v => u v - M) z := (hu z hz).sub contDiffAt_const
  have hb (p : ℂ) (hp : p ∈ frontier (ball c r)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ z in 𝓝[ball c r] p, u z - M < δ := by
    have hw := frontier_ball_subset_sphere hp
    exact (hf p (sphere_subset_closedBall hw)).continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds ((sub_nonpos.mpr (hs p hw)).trans_lt hδ))
  have hΔ (z : ℂ) (hz : z ∈ ball c r) (_ : 0 < u z - M) :
      0 ≤ planarLap (fun v => u v - M) z := by
    rw [planarLap_sub (hu _ (ball_subset_closedBall hz)) contDiffAt_const,
      show planarLap (fun _ => M) z = 0 by simp [planarLap],sub_zero]
    exact he z hz
  have hreg := fun z (hz : z ∈ ball c r) => hf z (ball_subset_closedBall hz)
  intro z hz
  exact sub_nonpos.mp (planar_maximum isOpen_ball isBounded_ball hreg hΔ
    (compact_positive_levels isOpen_ball isBounded_ball
      (fun v hv => (hreg _ hv).continuousAt.continuousWithinAt) hb) z hz)
end Disk


namespace Surviving
variable {ι : Type*} {l : Filter ι} {S : Surviving l}

/-- Hypotheses on the coefficients and equations in the limiting domain.
Isolated zeros may have arbitrary multiplicity. -/
structure ChartControl (S : Surviving l) : Prop where
  isolated : ∀ w ∈ S.D, ∀ᶠ v in 𝓝[≠] w, S.P v ≠ 0
  jointP : ∀ w ∈ S.D, Tendsto (Function.uncurry S.Pn) (l ×ˢ 𝓝 w) (𝓝 (S.P w))
  regular : ∀ K : Set ℂ, IsCompact K → K ⊆ S.D → ∀ᶠ t in l, ∀ w ∈ K,
    ContDiffAt ℝ ∞ (S.U t) w ∧ planarLap (S.U t) w =
      4 * ‖S.Pn t w‖^2 * Real.exp (2 * S.U t w)

private theorem compact_upper {K : Set ℂ} (hk : IsCompact K)
    (hb : ∀ x ∈ K, ∃ M : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, S.U p.1 p.2 ≤ M) :
    ∃ M : ℝ, ∀ᶠ t in l, ∀ x ∈ K, S.U t x ≤ M := by
  refine hk.induction_on (p := fun V => ∃ M : ℝ, ∀ᶠ t in l, ∀ x ∈ V, S.U t x ≤ M)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M,hm⟩
    exact ⟨M,hm.mono fun _ h x hx => h x (hst hx)⟩
  · rintro s t ⟨M,hm⟩ ⟨N,hn⟩
    refine ⟨max M N,?_⟩
    filter_upwards [hm,hn] with i hi hj
    rintro x (hx | hx)
    · exact (hi x hx).trans (le_max_left _ _)
    · exact (hj x hx).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨M,h⟩ := hb x hx
    obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp h
    exact ⟨{v | q v},mem_nhdsWithin_of_mem_nhds hq,M,
      hp.mono fun _ ht _ hw => he ht hw⟩

namespace ChartControl

private theorem norm_lower (h : S.ChartControl) (x : ℂ) (hx : x ∈ S.D) (hn : S.P x ≠ 0) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ closedBall x r ⊆ S.D ∧
      ∀ᶠ t in l, ∀ v ∈ ball x r, m ≤ ‖S.Pn t v‖ := by
  let m := ‖S.P x‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hn)
  have hb : ∀ᶠ p in l ×ˢ 𝓝 x, m < ‖S.Pn p.1 p.2‖ :=
    (h.jointP x hx).norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hn)))
  obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp hb
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (S.openD.mem_nhds hx) hq)
  refine ⟨r,m,hr,hm,fun _ hw => (hs hw).1,?_⟩
  filter_upwards [hp] with t ht
  exact fun v hv => le_of_lt (he ht (hs (ball_subset_closedBall hv)).2)

private theorem upper_near (x : ℂ) (r m : ℝ) (hr : 0 < r) :
    ∃ M : ℝ, ∀ᶠ v in 𝓝 x, v ∈ ball x r ∧ diskUpper x r m v ≤ M := by
  have hc := (diskUpper_smooth (c := x) (w := x) (m := m) (mem_ball_self hr)).continuousAt
  refine ⟨diskUpper x r m x + 1,?_⟩
  have hball : ∀ᶠ v in 𝓝 x, v ∈ ball x r := ball_mem_nhds x hr
  filter_upwards [hball, hc.eventually (gt_mem_nhds (lt_add_one (diskUpper x r m x)))]
    with v hv hv'
  exact ⟨hv,le_of_lt hv'⟩

theorem away (h : S.ChartControl) (x : ℂ) (hx : x ∈ S.D) (hn : S.P x ≠ 0) :
    ∃ M : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, S.U p.1 p.2 ≤ M := by
  obtain ⟨r,m,hr,hm,hs,hp⟩ := h.norm_lower x hx hn
  have hreg := h.regular _ (isCompact_closedBall x r) hs
  obtain ⟨M,hM⟩ := upper_near x r m hr
  refine ⟨M,?_⟩
  filter_upwards [(hp.and hreg).prod_mk hM] with y hy
  exact (disk_upper_compare (c := x) (u := S.U y.1) (P := S.Pn y.1) hr hm hy.1.1
    (fun v hv => (hy.1.2 v hv).1)
    (fun v hv => (hy.1.2 v (ball_subset_closedBall hv)).2) y.2 hy.2.1).trans hy.2.2

/-- Only the limiting boundary circle needs to be free of zeros. On the
approaching disks the number and multiplicities of the roots can vary. -/
theorem local_upper (h : S.ChartControl) (x : ℂ) (hx : x ∈ S.D) :
    ∃ M : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, S.U p.1 p.2 ≤ M := by
  have hi := eventually_nhdsWithin_iff.mp (h.isolated x hx)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (S.openD.mem_nhds hx) hi)
  have hsub : closedBall x r ⊆ S.D := fun _ hw => (hs hw).1
  have hfree (w) (hw : w ∈ sphere x r) : S.P w ≠ 0 := by
    apply (hs (sphere_subset_closedBall hw)).2
    intro he
    change w = x at he
    have hd := mem_sphere.mp hw
    rw [he,dist_self] at hd
    exact hr.ne hd
  obtain ⟨M,hM⟩ := compact_upper (S := S) (isCompact_sphere x r)
    (fun w hw => h.away w (hsub (sphere_subset_closedBall hw)) (hfree w hw))
  have hreg := h.regular _ (isCompact_closedBall x r) hsub
  refine ⟨M,?_⟩
  filter_upwards [(hM.and hreg).prod_mk
    (eventually_mem_set.mpr (ball_mem_nhds x hr))] with y hy
  refine maximum_from_circle (u := S.U y.1) (c := x) (r := r) (fun w hw => (hy.1.2 w hw).1) ?_ hy.1.1 y.2 hy.2
  intro w hw
  rw [(hy.1.2 w (ball_subset_closedBall hw)).2]
  positivity

/-- Uniform upper bound on arbitrary compact subsets of the limiting cut. -/
theorem uniform_upper (h : S.ChartControl) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ S.D) :
    ∃ M : ℝ, ∀ᶠ t in l, ∀ x ∈ K, S.U t x ≤ M :=
  compact_upper hk (fun x hx => h.local_upper x (hs hx))

/-- A lower bound alone now supplies the hypotheses of interior compactness. -/
theorem interiorBounds (h : S.ChartControl)
    (hp : ∀ w ∈ S.D, ContDiffAt ℝ ∞ S.P w)
    (hlo : ∀ x ∈ S.D, ∃ m : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, m ≤ S.U p.1 p.2) :
    S.InteriorBounds := by
  refine ⟨hp,h.jointP,h.regular,fun x hx => ?_⟩
  obtain ⟨A,hA⟩ := h.local_upper x hx
  obtain ⟨m,hm⟩ := hlo x hx
  refine ⟨max (-m) A, ?_⟩
  filter_upwards [hA,hm] with p hp' hp''
  exact abs_le.mpr ⟨by linarith only [hp'',le_max_left (-m) A], hp'.trans (le_max_right _ _)⟩

/-- The uniform lower barrier on the moving domains yields the local
lower bound used for changes of frame. -/
theorem local_lower_of_bounded
    {V : ι → Set ℂ} (hin : ∀ x ∈ S.D, ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ V p.1)
    {R M : ℝ} (hm : 0 < M)
    (hv : ∀ᶠ t in l, IsOpen (V t) ∧ (∀ z ∈ V t, ‖z‖ ≤ R) ∧
       (∀ z ∈ V t, ‖S.Pn t z‖ ≤ M) ∧ (∀ z ∈ V t, ContDiffAt ℝ ∞ (S.U t) z) ∧
       (∀ z ∈ V t, planarLap (S.U t) z =
         4 * ‖S.Pn t z‖^2 * Real.exp (2 * S.U t z)) ∧
       ∀ x ∈ frontier (V t), Tendsto (S.U t) (𝓝[V t] x) atTop) :
    ∀ x ∈ S.D, ∃ m : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, m ≤ S.U p.1 p.2 := by
  intro x hx
  refine ⟨-(R^2 + Real.log M), ?_⟩
  filter_upwards [hin x hx, tendsto_fst.eventually hv] with p h0 h1
  obtain ⟨ho,hr,hp',hs,he,hb⟩ := h1
  have H := cone_log_lower (P := S.Pn p.1) (v := S.U p.1) ho hm hr hp' hs he hb p.2 h0
  linarith only [H,sq_nonneg ‖p.2‖]

/-- For bounded moving cuts, the uniform lower barrier (15) and the
disk comparison together give precompactness. -/
theorem precompact (h : S.ChartControl) (hp : ∀ w ∈ S.D, ContDiffAt ℝ ∞ S.P w)
    {V : ι → Set ℂ} (hin : ∀ x ∈ S.D, ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ V p.1)
    {R M : ℝ} (hm : 0 < M)
    (hv : ∀ᶠ t in l, IsOpen (V t) ∧ (∀ z ∈ V t, ‖z‖ ≤ R) ∧
       (∀ z ∈ V t, ‖S.Pn t z‖ ≤ M) ∧ (∀ z ∈ V t, ContDiffAt ℝ ∞ (S.U t) z) ∧
       (∀ z ∈ V t, planarLap (S.U t) z =
         4 * ‖S.Pn t z‖^2 * Real.exp (2 * S.U t z)) ∧
       ∀ x ∈ frontier (V t), Tendsto (S.U t) (𝓝[V t] x) atTop) : S.Precompact :=
  (h.interiorBounds hp (local_lower_of_bounded hin hm hv)).precompact

end ChartControl
end Surviving
end Levi.ConePencil
