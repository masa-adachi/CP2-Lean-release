import Levi.PencilPoisson
import Levi.PencilCriticalHeight

/-!
# Harmonic barriers for the height exhaustions

A strict exterior disc gives a logarithmic barrier. At a regular level
of the height, Taylor's estimate supplies such a disc at every boundary
point. The harmonic collar has only countably many critical values.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse PlanarCompact
open scoped ContDiff RealInnerProductSpace

namespace PlanarPoisson

/-- Two-sided comparison data for the Perron construction. -/
def HasBarriers (D : Set ℂ) : Prop :=
  ∀ (g : ℂ → ℝ), ContinuousOn g (frontier D) → ∀ p ∈ frontier D, ∀ ε : ℝ, 0 < ε →
    ∃ u v, TruncRegular D u ∧ TruncRegular D v ∧
      (∀ z ∈ D, 0 ≤ planarLap u z ∧ planarLap v z ≤ 0) ∧
      (∀ z ∈ frontier D, u z ≤ g z ∧ g z ≤ v z) ∧ g p - ε ≤ u p ∧ v p ≤ g p + ε

/-- An exterior disc whose closure touches the set only at p. -/
def ExteriorDisc (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ c : ℂ, p ≠ c ∧ ∀ z ∈ closure D, z ≠ p → ‖p - c‖ < ‖z - c‖

variable {D : Set ℂ} {p : ℂ} {g : ℂ → ℝ}

private theorem ExteriorDisc.barrier (h : ExteriorDisc D p) :
    ∃ b : ℂ → ℝ, TruncRegular D b ∧ b p = 0 ∧
      (∀ z ∈ D, planarLap b z = 0) ∧ ∀ z ∈ closure D, z ≠ p → 0 < b z := by
  obtain ⟨c,hp,hc⟩ := h
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hn (z) (hz : z ∈ closure D) : z - c ≠ 0 := by
    by_cases hzp : z = p
    · exact hzp.symm ▸ sub_ne_zero.mpr hp
    exact norm_pos_iff.mp (ht.trans (hc z hz hzp))
  have ha (z : ℂ) : AnalyticAt ℂ (fun w => w - c) z := analyticAt_id.sub analyticAt_const
  have hs (z) (hz : z ∈ closure D) :
      ContDiffAt ℝ ∞ (fun w => Real.log ‖w - c‖) z :=
    (((ha z).contDiffAt.restrict_scalars ℝ).norm ℂ (hn z hz)).log (norm_ne_zero_iff.mpr (hn z hz))
  refine ⟨fun w => Real.log ‖w - c‖ - Real.log ‖p - c‖,
    ⟨fun z hz => (hs z (subset_closure hz)).sub contDiffAt_const,
     fun z hz => ((hs z hz).sub contDiffAt_const).continuousAt.continuousWithinAt⟩,
    sub_self _,?_,fun z hz hzp => sub_pos.mpr (Real.log_lt_log ht (hc z hz hzp))⟩
  intro z hz
  rw [planarLap_sub (hs z (subset_closure hz)) contDiffAt_const,
    planarLap_log_norm (ha z) (hn z (subset_closure hz))]
  simp [planarLap]

private theorem dominate (hb : Bornology.IsBounded D) (hg : ContinuousOn g (frontier D))
    (hp : p ∈ frontier D) {ε : ℝ} (hε : 0 < ε) {b : ℂ → ℝ} (hc : TruncRegular D b)
    (h0 : b p = 0) (h : ∀ z ∈ closure D, z ≠ p → 0 < b z) :
    ∃ M : ℝ, ∀ z ∈ frontier D, |g z - g p| ≤ ε + M * b z := by
  obtain ⟨r,hr,hd⟩ := Metric.continuousWithinAt_iff.mp (hg p hp) ε hε
  let K := frontier D ∩ (ball p r)ᶜ
  have hk : IsCompact K := hb.isCompact_closure.of_isClosed_subset
    (isClosed_frontier.inter isOpen_ball.isClosed_compl) (inter_subset_left.trans frontier_subset_closure)
  have hs (z) (hz : z ∈ K) : 0 < b z := h z (frontier_subset_closure hz.1) (by
    rintro rfl
    exact hz.2 (mem_ball_self hr))
  have hb' : ContinuousOn b K := hc.cont.mono (inter_subset_left.trans frontier_subset_closure)
  obtain ⟨M,hm⟩ := hk.bddAbove_image (((hg.mono inter_subset_left).sub
    (continuousOn_const (c := g p))).abs.div hb' (fun z hz => (hs z hz).ne'))
  refine ⟨max M 0,fun z hz => ?_⟩
  by_cases hnear : z ∈ ball p r
  · have hpos : 0 ≤ b z := by
      by_cases he : z = p
      · simp [he,h0]
      exact (h z (frontier_subset_closure hz) he).le
    have hl := hd hz (mem_ball.mp hnear)
    rw [Real.dist_eq] at hl
    exact hl.le.trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) hpos))
  have hz' : z ∈ K := ⟨hz,hnear⟩
  apply le_add_of_nonneg_of_le hε.le
  exact (div_le_iff₀ (hs z hz')).mp
    ((hm (mem_image_of_mem _ hz')).trans (le_max_left _ _))

open private lap_scaled from Levi.PencilIteration

/-- A bounded planar set with strict exterior discs has upper and lower
harmonic barriers for every continuous boundary value. -/
theorem barriers_of_discs (hb : Bornology.IsBounded D)
    (h : ∀ p ∈ frontier D, ExteriorDisc D p) : HasBarriers D := by
  intro g hg p hp ε hε
  obtain ⟨b,hb',h0,hl,hs⟩ := (h p hp).barrier
  obtain ⟨M,hm⟩ := dominate hb hg hp hε hb' h0 hs
  let u := fun z => (g p - ε) - M * b z
  let v := fun z => (g p + ε) + M * b z
  have hd : TruncRegular D (fun z => M * b z) :=
    ⟨fun z hz => contDiffAt_const.mul (hb'.smooth _ hz),continuousOn_const.mul hb'.cont⟩
  refine ⟨u,v,⟨fun z hz => contDiffAt_const.sub (hd.smooth _ hz),continuousOn_const.sub hd.cont⟩,
    ⟨fun z hz => contDiffAt_const.add (hd.smooth _ hz),continuousOn_const.add hd.cont⟩,
    ?_,?_,by simp [u,h0],by simp [v,h0]⟩
  · intro z hz
    unfold u v
    rw [planarLap_sub contDiffAt_const (hd.smooth z hz),planarLap_const_add,
      lap_scaled (hb'.smooth z hz),hl z hz]
    simp [planarLap]
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_le.mp (hm z hz)
    unfold u v
    constructor <;> linarith

/-- The first-order remainder is locally bounded by a quadratic. -/
private theorem quadratic_remainder (hg : ContDiffAt ℝ 2 g p) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ z ∈ ball p r,
      |g z - g p - fderiv ℝ g p (z-p)| ≤ M * ‖z-p‖ ^ 2 := by
  let M := ‖fderiv ℝ (fderiv ℝ g) p‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hd := hg.fderiv_right (m := 1) (by norm_num)
  have hb := (hd.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ (fderiv ℝ g) p‖ < M by unfold M; linarith))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((hg.eventually (by simp)).and hb)
  refine ⟨M,r,hm,hr,fun z hz => ?_⟩
  let s := closedBall p ‖z-p‖
  have hi : s ⊆ ball p r := closedBall_subset_ball (by rwa [mem_ball,dist_eq_norm] at hz)
  have he (v) (hv : v ∈ s) : ‖fderiv ℝ g v - fderiv ℝ g p‖ ≤ M * ‖z-p‖ := by
    have hu (a) (ha : a ∈ s) : ContDiffAt ℝ 2 g a := (h (hi ha)).1
    have hh := (convex_closedBall p ‖z-p‖).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ g) (C := M)
      (fun a ha => ((hu a ha).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
      (fun a ha => (h (hi ha)).2.le) (mem_closedBall_self (norm_nonneg _)) hv
    exact hh.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hm.le)
  rw [pow_two,← mul_assoc,← Real.norm_eq_abs]
  exact (convex_closedBall p ‖z-p‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun a ha => (show ContDiffAt ℝ 2 g a from (h (hi ha)).1).differentiableAt (by norm_num))
    he (mem_closedBall_self (norm_nonneg _)) (show z ∈ s from mem_closedBall.mpr (dist_eq_norm z p).le)

private theorem support (hg : ContDiffAt ℝ 2 g p) (h : ∀ z ∈ closure D, g p ≤ g z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ closure D, -(M * ‖z-p‖ ^ 2) ≤ fderiv ℝ g p (z-p) := by
  obtain ⟨C,r,hc,hr,hg'⟩ := quadratic_remainder hg
  let M := max C (‖fderiv ℝ g p‖ / r)
  have hM : C ≤ M := le_max_left _ _
  have hp := hc.trans_le hM
  refine ⟨M,hp,fun z hz => ?_⟩
  by_cases hn : z ∈ ball p r
  · have hl := (abs_le.mp (hg' z hn)).2
    linarith [h z hz,mul_le_mul_of_nonneg_right hM (sq_nonneg ‖z-p‖)]
  rw [mem_ball,dist_eq_norm,not_lt] at hn
  have hs : ‖fderiv ℝ g p‖ ≤ M * ‖z-p‖ :=
    ((div_le_iff₀ hr).mp (le_max_right C _)).trans (mul_le_mul_of_nonneg_left hn hp.le)
  have hd := (fderiv ℝ g p).le_opNorm (z-p)
  rw [Real.norm_eq_abs] at hd
  rw [pow_two,← mul_assoc]
  exact (abs_le.mp (hd.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))).1

private theorem represent (L : ℂ →L[ℝ] ℝ) : ∃ n : ℂ, ∀ z, ⟪z,n⟫ = L z := by
  refine ⟨(L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I,fun z => ?_⟩
  have he : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [show z = z.re • (1:ℂ) + z.im • Complex.I by
      simp only [Complex.real_smul,mul_one,Complex.re_add_im]]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [he,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← sq,← sq,← sq]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Regular boundary points of an upper level set have a strict
exterior disc, even if the defining function is only locally C². -/
theorem exterior_of_level (hg : ContDiffAt ℝ 2 g p) (hn : fderiv ℝ g p ≠ 0)
    (h : ∀ z ∈ closure D, g p ≤ g z) : ExteriorDisc D p := by
  obtain ⟨M,hM,hb⟩ := support hg h
  obtain ⟨n,he⟩ := represent (fderiv ℝ g p)
  have hne : n ≠ 0 := by
    rintro rfl
    apply hn
    ext z
    rw [← he]
    simp
  let t := 1 / (4*M)
  have ht : 0 < t := by unfold t; positivity
  have ht' : 4 * t * M = 1 := by unfold t; field_simp
  refine ⟨p - t • n,?_,fun z hz hzp => ?_⟩
  · exact sub_ne_zero.mp (by rw [sub_sub_cancel]; exact smul_ne_zero ht.ne' hne)
  rw [sub_sub_cancel,sub_sub_eq_add_sub,add_sub_right_comm]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,he]
  have hpos : 0 < ‖z-p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzp)) _
  linarith only [hpos,mul_le_mul_of_nonneg_left (hb z hz) ht.le,
    congrArg (fun a : ℝ => a * ‖z-p‖ ^ 2) ht']

end PlanarPoisson

namespace ConeCollar
open PlanarPoisson MeasureTheory

variable {D : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (C : ConeCollar D P g)

/-- Every regular level disjoint from the core has barriers. -/
theorem barriers_of_regular (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ z ∈ D, C.y z = ε → z ∉ C.K ∧ fderiv ℝ C.y z ≠ 0) :
    HasBarriers (C.truncate ε) := by
  have he (z) (hz : z ∈ closure (C.truncate ε)) : ε ≤ C.y z := by
    have h := C.cont z (C.closure_truncate ho hb hε hz)
    exact ContinuousWithinAt.closure_le hz continuousWithinAt_const
      (h.mono (fun _ hv => hv.1)) (fun _ hv => hv.2.le)
  apply barriers_of_discs (hb.subset fun _ hw => hw.1)
  intro p hp
  have hpD := C.closure_truncate ho hb hε (frontier_subset_closure hp)
  have hy : C.y p = ε := by
    refine le_antisymm (le_of_not_gt fun ht => hp.2 ?_) (he p (frontier_subset_closure hp))
    rw [(C.open_truncate ho ε).interior_eq]
    exact ⟨hpD,ht⟩
  obtain ⟨hk,hd⟩ := hreg p hpD hy
  exact exterior_of_level ((C.regular p hpD hk).of_le (WithTop.coe_le_coe.mpr le_top))
    hd (fun z hz => hy.trans_le (he z hz))

private theorem regular_heights (ho : IsOpen D) :
    ∃ a : ℝ, 0 < a ∧ ∃ S : Set ℝ, S.Countable ∧
      ∀ ε ∈ Ioo 0 a, ε ∉ S → ∀ z ∈ D, C.y z = ε → z ∉ C.K ∧ fderiv ℝ C.y z ≠ 0 := by
  obtain ⟨b,hb,hbc⟩ := C.core_bound 1
  let S := C.y '' {z | z ∈ D \ C.K ∧ fderiv ℝ C.y z = 0}
  have hs : S.Countable := countable_critical_height
    (ho.inter C.compact.isClosed.isOpen_compl) (fun z hz => C.regular z hz.1 hz.2)
    (fun z hz => C.harmonic z hz.1 hz.2)
  refine ⟨1 / (b+1),by positivity,S,hs,?_⟩
  intro ε hε hex z hz he
  have hn : z ∉ C.K := by
    intro hk
    have h := hbc z hk
    rw [he] at h
    linarith only [h,hε.1,(lt_div_iff₀ (by positivity : 0 < b+1)).mp hε.2]
  exact ⟨hn,fun h0 => hex ⟨z,⟨⟨hz,hn⟩,h0⟩,he⟩⟩

/-- No regularity of the original boundary is needed. On the harmonic
collar the critical values form a countable set. Choose positive regular
heights tending to zero, below the minimum height on the compact core. -/
theorem regular_exhaustion (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, PlanarPoisson.HasBarriers (C.truncate (ε n)) := by
  obtain ⟨a,ha,S,hs,hr⟩ := C.regular_heights ho
  have choice (n : ℕ) : ∃ t ∈ Ioo 0 (min a (1 / ((n:ℝ)+1))), t ∉ S := by
    by_contra! h
    have hi : Ioo 0 (min a (1 / ((n:ℝ)+1))) ⊆ S := fun x hx => h x hx
    exact (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr (by positivity)))
      (measure_mono_null hi (hs.measure_zero volume))
  choose ε hε hn using choice
  have hpos (n : ℕ) : 0 < ε n := (hε n).1
  refine ⟨ε,hpos,squeeze_zero (fun n => (hpos n).le)
    (fun n => (lt_min_iff.mp (hε n).2).2.le) tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  exact fun n => C.barriers_of_regular ho hb (hpos n)
    (hr _ ⟨hpos n,(lt_min_iff.mp (hε n).2).1⟩ (hn n))

end ConeCollar
end Levi.ConePencil
