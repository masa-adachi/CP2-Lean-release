import Levi.PencilSpatial

/-!
# Differentiating a family of elliptic equations in the parameter

An interior C¹ hypothesis on both sides of ΔU = V determines the limits
of the scalar parameter quotients and their Laplacians. If the differentiated
equation bootstraps spatial regularity, its solutions are smooth, and
the spatial derivatives of the quotients converge at moving points.
-/

noncomputable section
namespace Levi.ConePencil.Spatial
open Complex Set Filter Topology Levi.Transverse MovingLimits PlanarCompact Asymptotics
open scoped ContDiff

variable {U V : ℂ → ℂ → ℝ} {W : Set (ℂ × ℂ)} {x : ℂ × ℂ} {z w e : ℂ}

/-- Only the joint limit is needed in the interior. No boundary value
problem for the spatial derivatives of the quotients is required. -/
def QuotLimit (U : ℂ → ℂ → ℝ) (x : ℂ × ℂ) (e : ℂ) : Prop :=
  ∃ l : ℝ, Tendsto (fun p : (ℂ × ℂ) × ℝ => fiberQuot U e (p.1.1,p.2) p.1.2)
    (𝓝 x ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 l)

namespace QuotLimit

theorem joint (H : QuotLimit U x e) :
    Tendsto (fun p : (ℂ × ℂ) × ℝ => fiberQuot U e (p.1.1,p.2) p.1.2)
      (𝓝 x ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (along U e x)) := by
  obtain ⟨l,ht⟩ := H
  have hl : HasLineDerivAt ℝ (fun z => U z x.2) l x.1 e := by
    rw [hasLineDerivAt_iff_tendsto_slope_zero]
    exact ht.comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [along,hl.lineDeriv]
  exact ht

theorem line (H : QuotLimit U x e) :
    HasLineDerivAt ℝ (fun z => U z x.2) (along U e x) x.1 e := by
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  exact H.joint.comp (tendsto_const_nhds.prodMk tendsto_id)

theorem continuous_along (H : QuotLimit U x e)
    (hn : ∀ᶠ y in 𝓝 x, QuotLimit U y e) : ContinuousAt (along U e) x := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp H.joint (ε/2) (half_pos hε))
  filter_upwards [ha,hn] with y hy hny
  have K := hny
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (K.line.tendsto_slope_zero.dist
    (tendsto_const_nhds (x := along U e x))) ?_
  filter_upwards [hb] with t ht
  exact (hab hy ht).le

private theorem increment (H : QuotLimit U x e) {ε : ℝ} (hε : 0 < ε)
    {y : ℂ × ℂ → ℂ × ℂ} {t : ℂ × ℂ → ℝ} (hy : Tendsto y (𝓝 0) (𝓝 x))
    (ht : Tendsto t (𝓝 0) (𝓝 0)) :
    ∀ᶠ h in 𝓝 (0 : ℂ × ℂ),
      ‖U ((y h).1 + t h • e) (y h).2 - U (y h).1 (y h).2 - t h * along U e x‖ ≤ ε * |t h| := by
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp H.joint ε hε)
  filter_upwards [hy.eventually ha, ht.eventually (eventually_nhdsWithin_iff.mp hb)]
    with h hh hh'
  by_cases hn : t h = 0
  · simp [hn]
  have hq := hab hh (hh' hn)
  rw [dist_eq_norm] at hq
  convert mul_le_mul_of_nonneg_right hq.le (abs_nonneg (t h)) using 1
  rw [← Real.norm_eq_abs, ← norm_mul]
  congr 1
  unfold fiberQuot paramQuot
  dsimp
  field_simp

/-- Varying first the spatial point and then the two parameter coordinates
handles a simultaneous increment in both variables. -/
theorem frechet (Hx : QuotLimit U x 1) (Hy : QuotLimit U x I)
    (hw : DifferentiableAt ℝ (U x.1) x.2) :
    HasFDerivAt (fun y : ℂ × ℂ => U y.1 y.2) (jointDifferential U x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  have tx : Tendsto (fun h : ℂ × ℂ => h.1.re) (𝓝 0) (𝓝 0) :=
    (continuous_re.comp continuous_fst).continuousAt
  have ty : Tendsto (fun h : ℂ × ℂ => h.1.im) (𝓝 0) (𝓝 0) :=
    (continuous_im.comp continuous_fst).continuousAt
  have tw : Tendsto (@Prod.snd ℂ ℂ) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have ts : Tendsto (fun h : ℂ × ℂ => x.2 + h.2) (𝓝 0) (𝓝 x.2) := by
    simpa using (tendsto_const_nhds (x := x.2)).add tw
  have tm : Tendsto (fun h : ℂ × ℂ => x.1 + h.1.re • (1:ℂ)) (𝓝 0) (𝓝 x.1) := by
    simpa using (tendsto_const_nhds (x := x.1)).add (tx.smul_const (1:ℂ))
  have hs := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hw.hasFDerivAt) hδ
  filter_upwards [Hx.increment (x := (x.1,x.2)) hδ (tendsto_const_nhds.prodMk_nhds ts) tx,
    Hy.increment (x := (x.1,x.2)) hδ (tm.prodMk_nhds ts) ty,tw.eventually hs] with h hx hy hv
  have hh : x.1 + h.1.re • (1:ℂ) + h.1.im • I = x.1 + h.1 := by
    rw [add_assoc, real_smul, real_smul, mul_one, re_add_im]
  rw [hh] at hy
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) hv)
  have hbound : ε/3 * |h.1.re| + ε/3 * |h.1.im| + ε/3 * ‖h.2‖ ≤ ε * ‖h‖ := by
    have h₁ := (abs_re_le_norm h.1).trans (norm_fst_le h)
    have h₂ := (abs_im_le_norm h.1).trans (norm_fst_le h)
    linarith [mul_le_mul_of_nonneg_left h₁ hε.le,
      mul_le_mul_of_nonneg_left h₂ hε.le, mul_le_mul_of_nonneg_left (norm_snd_le h) hε.le]
  apply le_trans _ (hsum.trans hbound)
  refine le_of_eq (congrArg norm ?_)
  simp only [jointDifferential, spatial, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, show (ContinuousLinearMap.fst ℝ ℂ ℂ) h = h.1 from rfl,
    show (ContinuousLinearMap.snd ℝ ℂ ℂ) h = h.2 from rfl,
    ContinuousLinearMap.smul_apply, smul_eq_mul, reCLM_apply, imCLM_apply,Prod.fst_add,Prod.snd_add]
  ring

/-- Joint interior regularity of the observable. The smooth spatial estimates
enter as differentiability on individual fibers and continuity of the
spatial derivative. Parameter differentiability follows from joint convergence. -/
theorem joint_C1 {W : Set (ℂ × ℂ)} (ho : IsOpen W)
    (hx : ∀ x ∈ W, QuotLimit U x 1)
    (hy : ∀ x ∈ W, QuotLimit U x I)
    (hw : ∀ x ∈ W, DifferentiableAt ℝ (U x.1) x.2) (hc : ContinuousOn (spatial U) W) :
    ContDiffOn ℝ 1 (fun y : ℂ × ℂ => U y.1 y.2) W := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho,
    contDiffOn_zero]
  have hd (x) (h : x ∈ W) := (hx x h).frechet (hy x h) (hw x h)
  refine ⟨fun x h => (hd x h).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hdir : ContinuousOn (fun x => along U 1 x • reCLM + along U I x • imCLM) W := by
    intro x h
    have hW : ∀ᶠ y in 𝓝 x, y ∈ W := ho.mem_nhds h
    have ex := (hx x h).continuous_along (hW.mono hx)
    have ey := (hy x h).continuous_along (hW.mono hy)
    have ha := (ex.smul (continuousAt_const (y := reCLM))).add
      (ey.smul (continuousAt_const (y := imCLM)))
    exact ha.continuousWithinAt
  have hdiff : ContinuousOn (jointDifferential U) W :=
    (hdir.clm_comp (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℂ ℂ))).add
      (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℂ ℂ)))
  exact hdiff.congr (fun x h => (hd x h).fderiv)

end QuotLimit

private theorem lap_scaled {y : ℂ → ℝ} {z : ℂ} (hy : ContDiffAt ℝ ∞ y z) (b : ℝ) :
    planarLap (fun t => b * y t) z = b * planarLap y z := by
  have h (v : ℂ) :
      fderiv ℝ (fun t => fderiv ℝ (fun s => b * y s) t v) z =
      b • fderiv ℝ (fun t => fderiv ℝ y t v) z := by
    have hd := ((hy.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v))).differentiableAt (by simp)
    rw [← fderiv_const_mul hd]
    apply EventuallyEq.fderiv_eq
    filter_upwards [(hy.of_le (m := 1) (by simp)).eventually (by simp)] with t ht
    rw [fderiv_const_mul (ht.differentiableAt le_rfl)]
    rfl
  rw [planarLap,h,h,planarLap,mul_add]
  rfl

/-- Parameter derivative as a scalar observable in the plane. -/
def base (U : ℂ → ℂ → ℝ) (e z w : ℂ) : ℝ :=
  fderiv ℝ (Function.uncurry U) (z,w) (e,0)

/-- C¹ at the limit controls quotients at arbitrary nearby base points. -/
private theorem quot_converges (hu : ContDiffAt ℝ 1 (Function.uncurry U) (z,w)) (e : ℂ)
    {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z)) :
    Tendsto (fun i : ℕ × ℂ => fiberQuot U e (p i.1) i.2)
      (atTop ×ˢ 𝓝 w) (𝓝 (base U e z w)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 w
  let r := fun i : ℕ × ℂ => (p i.1).2
  let X := fun i : ℕ × ℂ => ((p i.1).1 + r i • e,i.2)
  let Y := fun i : ℕ × ℂ => ((p i.1).1,i.2)
  have hz : Tendsto (fun i : ℕ × ℂ => (p i.1).1) l (𝓝 z) := hp.fst.comp tendsto_fst
  have hr : Tendsto r l (𝓝[≠] (0:ℝ)) := hp.snd.comp tendsto_fst
  have he : Tendsto (fun i => (p i.1).1 + r i • e) l (𝓝 z) := by
    simpa using hz.add ((hr.mono_right nhdsWithin_le_nhds).smul_const e)
  have hxy : Tendsto (fun i => (X i,Y i)) l (𝓝 ((z,w),(z,w))) :=
    (he.prodMk_nhds tendsto_snd).prodMk_nhds (hz.prodMk_nhds tendsto_snd)
  have hd := hu.hasStrictFDerivAt le_rfl
  have hsub (i : ℕ × ℂ) : X i - Y i = r i • (e,(0:ℂ)) := by
    ext <;> simp [X,Y]
  have ho : (fun i => X i - Y i) =O[l] r := by
    apply IsBigO.of_bound ‖(e,(0:ℂ))‖
    filter_upwards with i
    rw [hsub,norm_smul,mul_comm]
  have ht := ((hd.isLittleO.comp_tendsto hxy).trans_isBigO ho).tendsto_inv_smul_nhds_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε,hr.eventually self_mem_nhdsWithin] with i hi hi0
  change r i ≠ 0 at hi0
  change dist ((r i)⁻¹ • (Function.uncurry U (X i) - Function.uncurry U (Y i) -
    fderiv ℝ (Function.uncurry U) (z,w) (X i - Y i))) 0 < ε at hi
  rw [dist_zero_right,hsub,map_smul,smul_sub,inv_smul_smul₀ hi0] at hi
  rw [dist_eq_norm]
  exact hi

private theorem quot_joint {A D : Set ℂ} (hs : A ×ˢ D ⊆ W) (hz : z ∈ A)
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry U) x) (e : ℂ)
    {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z)) :
    Joint D (fun n => fiberQuot U e (p n)) (base U e z) := by
  refine ⟨?_,fun y hy => quot_converges (hu (z,y) (hs ⟨hz,hy⟩)) e hp⟩
  intro y hy
  have h := ((hu (z,y) (hs ⟨hz,hy⟩)).fderiv_right (m := 0) (by simp)).continuousAt
  have ht : ContinuousAt (fun v => (z,v)) y := continuousAt_const.prodMk continuousAt_id
  exact ((ContinuousLinearMap.apply ℝ ℝ (e,(0:ℂ))).continuous.continuousAt.comp (h.comp ht)).continuousWithinAt

/-- The regularity step concerns the differentiated equation in one
fiber. It holds, for instance, for a linear equation with smooth coefficients. -/
structure First (U V : ℂ → ℂ → ℝ) (W : Set (ℂ × ℂ)) : Prop where
  opened : IsOpen W
  smooth : ∀ x ∈ W, ContDiffAt ℝ ∞ (U x.1) x.2
  equation : ∀ x ∈ W, planarLap (U x.1) x.2 = V x.1 x.2
  value : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry U) x
  rhs : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry V) x
  step : ∀ x ∈ W, ∀ e : ℂ, ∀ n : ℕ, ContDiffAt ℝ n (base U e x.1) x.2 →
    ContDiffAt ℝ n (base V e x.1) x.2

namespace First

private theorem regular_quot (H : First U V W) {A D : Set ℂ} (ha : IsOpen A)
    (hz : z ∈ A) (hs : A ×ˢ D ⊆ W) (e : ℂ) :
    ∀ᶠ p in paramFilter z, ∀ y ∈ D, ContDiffAt ℝ ∞ (fiberQuot U e p) y ∧
      planarLap (fiberQuot U e p) y = fiberQuot V e p y ∧
      ∀ v, fderiv ℝ (fiberQuot U e p) y v = fiberQuot (directional U v) e p y := by
  have h₁ : Tendsto Prod.fst (paramFilter z) (𝓝 z) := tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℂ ℝ) (paramFilter z) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₃ : Tendsto (fun p : ℂ × ℝ => p.1 + p.2 • e) (paramFilter z) (𝓝 z) := by
    simpa using h₁.add (h₂.smul_const e)
  filter_upwards [h₁.eventually (ha.mem_nhds hz),h₃.eventually (ha.mem_nhds hz)]
    with p hp hq y hy
  have hx := hs (show (p.1 + p.2 • e,y) ∈ A ×ˢ D from ⟨hq,hy⟩)
  have hx' := hs (show (p.1,y) ∈ A ×ˢ D from ⟨hp,hy⟩)
  have h := H.smooth _ hx
  have h' := H.smooth _ hx'
  refine ⟨contDiffAt_const.mul (h.sub h'),?_,fun v => ?_⟩
  · unfold fiberQuot paramQuot
    rw [lap_scaled (h.sub h'),planarLap_sub h h',H.equation _ hx,H.equation _ hx']
  · have hd := (((h.differentiableAt (by simp)).hasFDerivAt.sub
      (h'.differentiableAt (by simp)).hasFDerivAt).const_mul p.2⁻¹).fderiv
    unfold fiberQuot paramQuot directional
    rw [hd]
    rfl

private theorem jets (H : First U V W) {A D : Set ℂ} (ha : IsOpen A) (hd : IsOpen D)
    (hz : z ∈ A) (hs : A ×ˢ D ⊆ W) (e : ℂ) {p : ℕ → ℂ × ℝ}
    (hp : Tendsto p atTop (paramFilter z)) :
    (∀ y ∈ D, ContDiffAt ℝ ∞ (base U e z) y ∧ planarLap (base U e z) y = base V e z y) ∧
    ∀ y ∈ D, ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 y) → ∀ a,
      Tendsto (fun n => fiberQuot (directional U a) e (p n) (v n))
        atTop (𝓝 (fderiv ℝ (base U e z) y a)) := by
  have hu := quot_joint hs hz H.value e hp
  have hv := quot_joint hs hz H.rhs e hp
  have hr := hp.eventually (H.regular_quot ha hz hs e)
  let u := fun n => fiberQuot U e (p n)
  have hl : Joint D (fun n => planarLap (u n)) (base V e z) := by
    refine ⟨hv.cont,fun y hy => (hv.lim y hy).congr' ?_⟩
    filter_upwards [tendsto_fst.eventually hr,tendsto_snd.eventually (hd.mem_nhds hy)]
      with q hq hy'
    exact (hq _ hy').2.1.symm
  have hb : BoundedTail D u := by
    intro y hy
    let M := |base U e z y| + |base V e z y| + 1
    refine ⟨M,by unfold M; positivity,?_⟩
    have hx : |base U e z y| < M := by unfold M; linarith [abs_nonneg (base V e z y)]
    have hx' : |base V e z y| < M := by unfold M; linarith [abs_nonneg (base U e z y)]
    filter_upwards [tendsto_fst.eventually hr,tendsto_snd.eventually (hd.mem_nhds hy),
      (hu.lim y hy).abs.eventually (gt_mem_nhds hx),
      (hl.lim y hy).abs.eventually (gt_mem_nhds hx')] with q hq hy' hm hm'
    exact ⟨(hq _ hy').1,hm.le,hm'.le⟩
  have hsm := smooth_limit (v := fun _ => u) (F := fun _ => base U e z)
    (G := fun _ => base V e z) hd (fun _ => hb) (fun _ => hu) (fun _ => hl)
    (fun n hh _ y hy => (H.step (z,y) (hs ⟨hz,hy⟩) e n
      ((hh 0).contDiffAt (hd.mem_nhds hy))).contDiffWithinAt) 0
  refine ⟨hsm,?_⟩
  have hl' : Joint D (fun n => planarLap (u n)) (planarLap (base U e z)) := by
    refine ⟨hl.cont.congr (fun y hy => (hsm y hy).2),?_⟩
    intro y hy
    rw [(hsm y hy).2]
    exact hl.lim y hy
  intro y hy v ht a
  have hg := moving_gradient hd (fun x hx => (hsm x hx).1) hu hl' (fun K _ hk =>
    hr.mono (fun _ hn x hx => (hn x (hk hx)).1)) y hy ht
  apply (((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto _).comp hg).congr'
  filter_upwards [ht.eventually (hd.mem_nhds hy),hr] with n hn hn'
  exact (hn' _ hn).2.2 a

theorem smooth_base (H : First U V W) (hx : (z,w) ∈ W) (e : ℂ) :
    ContDiffAt ℝ ∞ (base U e z) w ∧ planarLap (base U e z) w = base V e z w := by
  obtain ⟨A,D,ha,hd,hz,hw,hs⟩ := rectangle H.opened hx
  obtain ⟨p,hp⟩ := ((𝓝 z) ×ˢ (𝓝[≠] (0:ℝ))).exists_seq_tendsto
  exact (H.jets ha hd hz hs e hp).1 w hw

theorem quot (H : First U V W) (hx : (z,w) ∈ W) (a e : ℂ) :
    QuotLimit (directional U a) (z,w) e := by
  obtain ⟨A,D,ha,hd,hz,hw,hs⟩ := rectangle H.opened hx
  refine ⟨fderiv ℝ (base U e z) w a,tendsto_of_subseq_tendsto ?_⟩
  intro p hp
  let q := fun n => ((p n).1.1,(p n).2)
  have hq : Tendsto q atTop (paramFilter z) := hp.fst.fst_nhds.prodMk hp.snd
  exact ⟨id,(H.jets ha hd hz hs e hq).2 w hw _ hp.fst.snd_nhds a⟩

end First

private theorem swap {f : ℂ → ℝ} (h : ContDiffAt ℝ 2 f w) (a b : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ f y a) w b = fderiv ℝ (fun y => fderiv ℝ f y b) w a := by
  have hs := h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have he (v c : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ f y v) w c = fderiv ℝ (fderiv ℝ f) w c v := by
    rw [(hd.clm_apply (hasFDerivAt_const v w)).fderiv]
    simp
  rw [he,he,hs b a]

theorem smooth_spatial {f : ℂ → ℝ} (h : ContDiffAt ℝ ∞ f w) (a : ℂ) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y a) w :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- A constant spatial direction commutes with the planar Laplacian. -/
theorem lap_spatial {f : ℂ → ℝ} (h : ContDiffAt ℝ ∞ f w) (a : ℂ) :
    planarLap (fun y => fderiv ℝ f y a) w = fderiv ℝ (planarLap f) w a := by
  have ed (b : ℂ) := (smooth_spatial (smooth_spatial h b) b).differentiableAt (by simp)
  have hc (b : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ (fun u => fderiv ℝ f u a) y b) w b =
      fderiv ℝ (fun y => fderiv ℝ (fun u => fderiv ℝ f u b) y b) w a := by
    have he : (fun y => fderiv ℝ (fun u => fderiv ℝ f u a) y b) =ᶠ[𝓝 w]
        fun y => fderiv ℝ (fun u => fderiv ℝ f u b) y a :=
      ((h.of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)).mono (fun _ hy => swap hy a b)
    rw [he.fderiv_eq]
    exact swap ((smooth_spatial h b).of_le (WithTop.coe_le_coe.mpr le_top)) a b
  unfold planarLap
  rw [hc,hc,fderiv_add (ed 1) (ed I)]
  rfl

theorem spatial_eq (hu : ContDiffAt ℝ 1 (Function.uncurry U) x) (a : ℂ) :
    directional U a x.1 x.2 = fderiv ℝ (Function.uncurry U) x (0,a) := by
  have ht := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hh := ((hu.differentiableAt le_rfl).hasFDerivAt.comp x.2 ht).fderiv
  change fderiv ℝ (Function.uncurry U ∘ fun y => (x.1,id y)) x.2 a = _
  rw [hh]
  rfl

theorem continuous_directional (ho : IsOpen W)
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry U) x) (a : ℂ) :
    ContinuousOn (Function.uncurry (directional U a)) W := by
  intro x hx
  have hc := ((hu x hx).fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := ((0:ℂ),a)))
  apply ContinuousAt.continuousWithinAt
  apply hc.continuousAt.congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (spatial_eq (hu y hy) a).symm

namespace First

theorem differentiated (H : First U V W) (a : ℂ) :
    Graph (directional U a) (directional V a) W := by
  refine ⟨H.opened,fun x hx => smooth_spatial (H.smooth x hx) a,?_,
    continuous_directional H.opened H.value a,continuous_directional H.opened H.rhs a⟩
  intro x hx
  have he : planarLap (U x.1) =ᶠ[𝓝 x.2] V x.1 := by
    have hc : ContinuousAt (fun y => (x.1,y)) x.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (H.opened.mem_nhds hx)] with y hy
    exact H.equation (x.1,y) hy
  exact (lap_spatial (H.smooth x hx) a).trans (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) he.fderiv_eq)

/-- The first spatial derivatives have a continuous joint differential. -/
theorem directional_C1 (H : First U V W) (a : ℂ) :
    ContDiffOn ℝ 1 (Function.uncurry (directional U a)) W := by
  have G := H.differentiated a
  exact QuotLimit.joint_C1 H.opened (fun _ h => H.quot h a 1) (fun _ h => H.quot h a I)
    (fun x h => (G.smooth x h).differentiableAt (by simp)) G.continuous

end First
end Levi.ConePencil.Spatial
