import Levi.PencilMorseMap
import Levi.PencilMorsePiece

/-!
# A metric contact chart constructed at a quadratic tangency

Both conormal equations follow by differentiating one first integral.
The solved metric is pulled back to the normal form on a uniform family
of relatively compact pieces. A lower bound in the affine frame controls
the circular boundary. The diameter trace comes from each individual
ordinary fiber.
-/

noncomputable section
namespace Levi.ConePencil.MorseChart
open Levi.CP2 Set Filter Topology Metric

variable {d : ℕ} {F : Form d} {M : Set P} {z c : ℂ}
variable (D : MorseChart F M z c)

theorem frame (U : ℂ × ℂ → ℝ) : ∀ᶠ p in 𝓝 (z,(0:ℂ)),
    2 * p.2 = D.g p * pullVertical (affineFamily F U) id D.W p ∧
    deriv D.q p.1 = D.g p * pullHorizontal (affineFamily F U) id D.W p := by
  filter_upwards [D.eq_V.eventuallyEq_nhds, D.W_hol.eventually_analyticAt,
    (show ContinuousAt Prod.fst (z,(0:ℂ)) from continuousAt_fst).eventually D.q_hol.eventually_analyticAt,
    D.Y_lim.eventually D.I.hol.eventually_analyticAt, D.Y_lim.eventually D.I.horizontal,
    D.Y_lim.eventually D.I.vertical] with p he hw hq hV hh hv
  have hd := he.fderiv_eq (𝕜 := ℂ)
  have hY : HasFDerivAt D.Y _ p :=
    (hasFDerivAt_fst (𝕜 := ℂ)).prodMk hw.differentiableAt.hasFDerivAt
  have h₀ := hq.differentiableAt.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℂ))
  have h₁ := ((hasDerivAt_id' p.2).pow 2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℂ))
  have h₂ : HasFDerivAt D.V _ p := h₀.add h₁
  rw [fderiv_comp _ hV.differentiableAt hY.differentiableAt,hY.fderiv,h₂.fderiv] at hd
  have h₃ (a : ℂ) : fderiv ℂ D.I.V (D.Y p) (0,a) =
      a * (D.g p * F.A ![p.1,1,D.W p] 2) := by
    rw [show ((0,a) : ℂ × ℂ) = a • ((0,1):ℂ × ℂ) by simp, map_smul,hv]
    rfl
  have h₄ (a : ℂ) : fderiv ℂ D.I.V (D.Y p) (1,a) =
      D.g p * F.A ![p.1,1,D.W p] 0 + a * (D.g p * F.A ![p.1,1,D.W p] 2) := by
    rw [show ((1,a) : ℂ × ℂ) = (1,0) + ((0,a):ℂ × ℂ) by simp,map_add,hh,h₃]
    rfl
  constructor
  · have h := DFunLike.congr_fun hd ((0,1) : ℂ × ℂ)
    simp [h₃] at h
    simp [pullVertical,affineFamily,fiberChart]
    linear_combination -h
  · have h := DFunLike.congr_fun hd ((1,0) : ℂ × ℂ)
    simp [h₄] at h
    simp [pullHorizontal,affineFamily,fiberChart]
    linear_combination -h

theorem slice : ∀ᶠ p in 𝓝 (z,(0:ℂ)), SliceFrame F M p.1
    (fun x => D.q p.1 + x^2) (fun x => D.W (p.1,x))
    (fun w => D.I.g (p.1,w)) (fun w => D.I.V (p.1,w)) p.2 := by
  filter_upwards [D.eq_V.eventuallyEq_nhds,D.W_hol.eventually_analyticAt,
    D.Y_lim.eventually D.I.hol.eventually_analyticAt.eventually_nhds,
    D.Y_lim.eventually D.I.unit.eventually_analyticAt,
    D.g_hol.continuousAt.eventually_ne D.g_ne,D.Y_lim.eventually D.I.real.eventually_nhds,
    D.Y_lim.eventually D.I.vertical.eventually_nhds] with p he hw hV hg hn hr hv
  have h (x : ℂ) : AnalyticAt ℂ (fun w => (p.1,w)) x := analyticAt_const.prod analyticAt_id
  have ht : Tendsto (fun w => (p.1,w)) (𝓝 (D.W p)) (𝓝 (D.Y p)) := (h _).continuousAt.tendsto
  refine ⟨hV.self_of_nhds.comp (f := fun w => (p.1,w)) (h _),hg.comp (f := fun w => (p.1,w)) (h _),hn,hw.comp (f := fun w => (p.1,w)) (h _),
    he.comp_tendsto (h p.2).continuousAt.tendsto,?_,ht.eventually hr⟩
  filter_upwards [ht.eventually hV,ht.eventually hv] with w hV' hv'
  rw [← hv']
  exact (hV'.differentiableAt.hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w p.1).prodMk (hasDerivAt_id' w))).deriv


theorem ordinary_height : ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z, 0 < height (D.q t) := by
  have ht : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 z) (𝓝 (z,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hw : ContinuousAt (fun p => fderiv ℂ D.W p (0,1)) (z,0) :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      D.W_hol.fderiv).continuousAt
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually D.real),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually (D.frame 0)),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually (hw.eventually_ne D.W_ne)),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually
      (D.g_hol.continuousAt.eventually_ne D.g_ne))] with t ht hr he hw hg
  apply abs_pos.mpr
  intro h
  apply ht
  right
  refine ⟨D.Y (t,0),⟨hr.mpr (by simpa [V] using h),?_⟩,rfl⟩
  have hh := he.1.symm
  rw [mul_zero, mul_eq_zero, or_iff_right hg, pullVertical, mul_eq_zero, or_iff_left hw] at hh
  exact hh

theorem V_cont (t : ℂ) : Continuous (fun s => D.V (t,s)) := by
  change Continuous (fun s : ℂ => D.q t + s^2)
  exact continuous_const.add (continuous_id.pow 2)

/-- A small model radius works in every sufficiently close fiber.
The compact set includes both sides of the real diameter. -/
theorem patch {G : ℂ × ℂ → Prop} (hG : ∀ᶠ p in 𝓝 (z,(0:ℂ)), G p) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 z, ‖D.q t‖ < R / 4 ∧
      IsCompact {s : ℂ | ‖D.V (t,s)‖ ≤ R} ∧ ∀ s, ‖D.V (t,s)‖ ≤ R → G (t,s) := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hG
  let R := r ^ 2 / 4
  have hR : 0 < R := by unfold R; positivity
  have ht : Tendsto D.q (𝓝 z) (𝓝 0) := by simpa only [D.q_zero] using D.q_hol.continuousAt.tendsto
  refine ⟨R,hR,?_⟩
  filter_upwards [ball_mem_nhds z hr,ht.eventually (ball_mem_nhds (0:ℂ)
    (by positivity : 0 < R / 4))] with t ht hq
  have hq' : ‖D.q t‖ < R / 4 := by simpa using hq
  have hb (s : ℂ) (h : ‖D.V (t,s)‖ ≤ R) : ‖s‖ < r := by
    change ‖D.q t + s^2‖ ≤ R at h
    have h' := norm_sub_le (D.q t + s ^ 2) (D.q t)
    rw [add_sub_cancel_left,norm_pow] at h'
    unfold R at *
    nlinarith
  refine ⟨hq',?_,?_⟩
  · refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      (isClosed_le (D.V_cont t).norm continuous_const) ?_
    intro s hs
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (hb s hs).le)
  · intro s h
    exact hs (t,s) (by rw [mem_ball,Prod.dist_eq,dist_zero_right]; exact max_lt (mem_ball.mp ht) (hb s h))

theorem lower (U : ℂ × ℂ → ℝ) (hl : ∃ L : ℝ, ∀ᶠ q in 𝓝 (z,c),
    q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ U q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in 𝓝 (z,(0:ℂ)), p.1 ∉ badParameters F M →
      0 < height (D.V p) → -L ≤ D.u U p.1 p.2 := by
  obtain ⟨L,hL⟩ := hl
  let A := Real.log ‖D.g (z,0)‖ + 1
  have hh : ∀ᶠ p in 𝓝 (z,(0:ℂ)), Real.log ‖D.g p‖ < A :=
    (D.g_hol.continuousAt.norm.log (norm_ne_zero_iff.mpr D.g_ne)).eventually
      (gt_mem_nhds (show Real.log ‖D.g (z,0)‖ < A by unfold A; linarith))
  refine ⟨|A-L|,abs_nonneg _,?_⟩
  filter_upwards [D.Y_lim.eventually hL,D.real,hh] with p hp hr hh ht h
  have hm : affinePoint (D.Y p) ∉ M := fun hm => abs_pos.mp h (hr.mp hm)
  change -|A-L| ≤ U (D.Y p) - Real.log ‖D.g p‖
  linarith [le_abs_self (A-L),hp ht hm]


theorem pieces (S : SolvedPencil F M) (hl : ∃ L : ℝ, ∀ᶠ q in 𝓝 (z,c),
    q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ S.U q) :
    ∃ R L : ℝ, 0 < R ∧ 0 ≤ L ∧ ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z,
      0 < height (D.q t) ∧ (∀ ξ : ℂ, ‖ξ‖ < contactRadius (D.q t) → ξ ∈ D.domain R t) ∧
      BoundaryPiece (D.domain R t) (fun ξ => D.q t + ξ ^ 2) (D.u S.U t) R L := by
  obtain ⟨L,hL,hl⟩ := D.lower S.U hl
  obtain ⟨R,hR,hr⟩ := D.patch (D.slice.and hl)
  refine ⟨R,L,hR,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,D.ordinary_height,
    eventually_nhdsWithin_of_eventually_nhds hr] with t ht hq h
  obtain ⟨hsmall,hcompact,h⟩ := h
  have ho : IsOpen (D.domain R t) :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp (D.V_cont t)).abs).inter
      (isOpen_lt (D.V_cont t).norm continuous_const)
  have hs : D.domain R t ⊆ {s : ℂ | ‖D.V (t,s)‖ ≤ R} := fun _ h => h.2.le
  have hc := closure_minimal hs hcompact.isClosed
  refine ⟨hq,?_,?_⟩
  · intro s hs
    obtain ⟨hn,hh,_⟩ := contact_disc hsmall.le hs.le
    exact ⟨lt_of_lt_of_le (half_pos hq) hh,lt_of_le_of_lt hn (half_lt_self hR)⟩
  · refine boundary_piece_of_frame S ht hR hL _ ho (hcompact.isBounded.subset hs)
      (fun s => D.q t + s^2) (fun s => D.W (t,s)) (fun w => D.I.g (t,w))
      (fun w => D.I.V (t,w)) (fun _ hx => hx) (fun x hx => (h x (hc hx)).1) ?_
    intro s hs hh
    have hn : ‖D.V (t,s)‖ ≤ R := hc hs.1
    refine ⟨hn.eq_or_lt.resolve_right fun h => hs.2 (ho.interior_eq.symm ▸
      (show s ∈ D.domain R t from ⟨hh,h⟩)),(h s hn).2 ht hh⟩


/-- Local coefficients in the frame dv. -/
def model (U : ℂ × ℂ → ℝ) : MetricFamily :=
  ⟨fun p => 2 * p.2, fun p => deriv D.q p.1, fun p => D.u U p.1 p.2⟩

theorem overlap (U : ℂ × ℂ → ℝ) (hd : ∀ t ∉ badParameters F M,
    ∀ w, affinePoint (t,w) ∉ M → DifferentiableAt ℝ U (t,w)) :
    ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z,
      ChartTransition (D.model U) (affineFamily F U) (t,0) id D.W D.g := by
  have ht : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 z) (𝓝 (z,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hw : ContinuousAt (fun p => fderiv ℂ D.W p (0,1)) (z,0) :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      D.W_hol.fderiv).continuousAt
  have hn := D.g_hol.continuousAt.eventually_ne D.g_ne
  have he := (D.frame U).and hn
  filter_upwards [self_mem_nhdsWithin,D.ordinary_height,
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually D.real),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually he.eventually_nhds),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually D.W_hol.eventually_analyticAt),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually (hw.eventually_ne D.W_ne)),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually D.g_hol.eventually_analyticAt)]
    with t ht hq hr he hw hw' hg
  have hn := he.self_of_nhds.2
  have hm : affinePoint (D.Y (t,0)) ∉ M := by
    intro hh
    exact abs_pos.mp hq (by simpa [V] using hr.mp hh)
  have hU : DifferentiableAt ℝ U (D.Y (t,0)) := hd t ht _ hm
  have hY : AnalyticAt ℂ D.Y (t,0) := analyticAt_fst.prod hw
  have hl : DifferentiableAt ℝ (fun p => Real.log ‖D.g p‖) (t,0) :=
    ((hg.differentiableAt.restrictScalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  refine {
    base := analyticAt_id
    fiber := hw
    unit := hg
    base_ne := by simp
    fiber_ne := hw'
    unit_ne := hn
    targetP := affine_diff F _ 2
    targetQ := affine_diff F _ 0
    sourceU := (hU.comp _ (hY.differentiableAt.restrictScalars ℝ)).sub hl
    targetU := hU
    vertical := he.mono fun _ h => h.1.1
    horizontal := he.mono fun _ h => h.1.2
    contact := mul_zero _
    simple := ?_
    density := ?_ }
  · have hP : fderiv ℂ (D.model U).P (t,0) =
        (2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ :=
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (t,(0:ℂ)))).const_mul 2).fderiv
    simp [hP]
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    have hy : Tendsto (fun x : ℂ => (t,x)) (𝓝 0) (𝓝 (t,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hy.eventually he] with x hx
    have h₁ : 2*x = D.g (t,x) * pullVertical (affineFamily F U) id D.W (t,x) := hx.1.1
    have h₂ : D.g (t,x) ≠ 0 := hx.2
    simp only [MetricFamily.ρ,MetricFamily.p,model,u,h₁,pullVertical,fiberChart,id_eq,Y,
      norm_mul,Real.exp_sub,Real.exp_log (norm_pos_iff.mpr h₂)]
    simp only [affineFamily]
    have h₃ := norm_ne_zero_iff.mpr h₂
    field_simp
    ring

include D in
/-- A boundary contact for the canonical family of solved metrics. -/
theorem boundary_contact (S : SolvedPencil F M)
    (hl : ∃ L : ℝ, ∀ᶠ q in 𝓝 (z,c),
      q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ S.U q)
    (hd : ∀ t ∉ badParameters F M, ∀ w, affinePoint (t,w) ∉ M →
      DifferentiableAt ℝ S.U (t,w)) :
    ∃ E : BoundaryContact (affineFamily F S.U) (badParameters F M) z,
      ContinuousAt E.W (z,0) ∧ E.W (z,0) = c := by
  obtain ⟨R,L,hR,hL,h⟩ := D.pieces S hl
  let A : ContactData (badParameters F M) z :=
    ⟨D.q,D.q_hol,D.q_zero,D.u S.U,R,L,hR,hL,D.domain R,h,fun _ => 0,continuousAt_const⟩
  exact ⟨⟨A,D.W,D.g,D.g_hol,D.g_ne,D.overlap S.U hd⟩,D.W_hol.continuousAt,D.W_zero⟩

end Levi.ConePencil.MorseChart
