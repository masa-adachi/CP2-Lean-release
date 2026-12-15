import Levi.PencilExceptionalBounds

/-!
# A bounded fiber coordinate near the exceptional parameter

Omit a point of the opposite open side on the distinguished line.
The coordinate x = 1/(w-a) in the second base chart corresponds to
s = tx in the original chart with omitted point a/t. Homogeneity
removes the apparent singularity of the vertical coefficient. The
comparison and gradient bounds apply to the original solved metrics.
-/

noncomputable section
namespace Levi.ConePencil.SolvedPencil
open Levi.CP2 Levi.Transverse Filter Topology Set Metric
open scoped ContDiff Classical

variable {d : ℕ} {F : Form d} {M : Set P} {a x w t : ℂ}

namespace Exceptional

def direction (a t : ℂ) : Vec := ![1,t,a]

def lift (a : ℂ) (p : ℂ × ℂ) : Vec := p.2 • direction a p.1 + ![0,0,1]

def loc (a : ℂ) (p : ℂ × ℂ) : P := point (lift a p)

def kernel (F : Form d) (a : ℂ) (p : ℂ × ℂ) : ℂ := pairing F (lift a p) (direction a p.1)

def logarithm (S : SolvedPencil F M) (a : ℂ) (p : ℂ × ℂ) : ℝ :=
  S.localU (a/p.1) (p.1⁻¹,p.1*p.2)

private theorem direction_cont (a : ℂ) : Continuous (direction a) := by
  apply continuous_pi
  intro i
  match i with
  | 0 => exact continuous_const
  | 1 => exact continuous_id
  | 2 => exact continuous_const

private theorem lift_cont (a : ℂ) : Continuous (lift a) :=
  (continuous_snd.smul ((direction_cont a).comp continuous_fst)).add continuous_const

theorem kernel_cont (F : Form d) (a : ℂ) : Continuous (kernel F a) :=
  continuous_finset_sum Finset.univ fun i _ => (((F.entire i).continuous).comp (lift_cont a)).mul
    ((continuous_apply i).comp ((direction_cont a).comp continuous_fst))

theorem loc_cont (a : ℂ) : Continuous (loc a) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hn : lift a p ≠ 0 := by
    by_cases hs : p.2 = 0
    · exact nonzero_of_coord (i := 2) (by simp [lift,hs])
    · exact nonzero_of_coord (i := 0) (by simp [lift,direction,hs])
  exact (continuousAt_point hn).comp (f := lift a) (lift_cont a).continuousAt

theorem lift_inverse (t a : ℂ) (hx : x ≠ 0) :
    lift a (t,x) = x • (![1,t,x⁻¹+a] : Vec) := by
  ext i
  fin_cases i <;> simp [lift,direction,mul_add,mul_inv_cancel₀ hx,add_comm]

theorem loc_inverse (t a : ℂ) (hx : x ≠ 0) :
    loc a (t,x) = point ![1,t,x⁻¹+a] := by
  rw [loc,lift_inverse t a hx,point_smul (nonzero_of_coord (i := 0) one_ne_zero) hx]

private theorem direction_switch (a : ℂ) (ht : t ≠ 0) :
    direction a t = t • (![t⁻¹,1,a/t] : Vec) := by
  ext i
  fin_cases i <;> simp [direction,mul_inv_cancel₀ ht,mul_div_cancel₀ _ ht]

theorem lift_switch (a x : ℂ) (ht : t ≠ 0) :
    lift a (t,x) = omittedLift t⁻¹ (a/t) (t*x) := by
  simp only [lift,omittedLift,direction_switch a ht,smul_smul,mul_comm x t]

theorem loc_switch (a x : ℂ) (ht : t ≠ 0) :
    loc a (t,x) = omittedPoint t⁻¹ (a/t) (t*x) :=
  congrArg point (lift_switch a x ht)

theorem kernel_switch (F : Form d) (a x : ℂ) (ht : t ≠ 0) :
    kernel F a (t,x) = t * omittedP F t⁻¹ (a/t) (t*x) := by
  simp only [kernel,lift_switch a x ht,direction_switch a ht,pairing_smul,omittedP]

theorem isolated (hF : AtCenter F)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0) (a x : ℂ) :
    ∀ᶠ v in 𝓝[≠] x, kernel F a (0,v) ≠ 0 := by
  obtain ⟨b,_,hb⟩ := hF.exact_finite_roots _ hs
  have hn (y : ℂ) : ∀ᶠ v in 𝓝[≠] x, v ≠ y := by
    by_cases he : x = y
    · subst y
      exact self_mem_nhdsWithin
    exact (continuousAt_id.eventually_ne he).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ v in 𝓝[≠] x, ∀ y : ↥b, v ≠ (y.val-a)⁻¹ := eventually_all.mpr fun _ => hn _
  filter_upwards [h,hn 0] with v hv hv₀ hz
  have hr : pairing F (lift a (0,v)) (v • direction a 0 + ![0,0,1]) = 0 :=
    F.radial (lift a (0,v))
  rw [pairing_add,pairing_smul,show pairing F (lift a (0,v)) (direction a 0) = 0 from hz,
    mul_zero,zero_add] at hr
  have he : F.A (lift a (0,v)) 2 = 0 := by
    simpa [pairing,Fin.sum_univ_three] using hr
  rw [lift_inverse _ _ hv₀,F.hom] at he
  have hy := (hb (v⁻¹+a)).mpr ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hv₀))
  exact hv ⟨_,hy⟩ (by simp)

theorem regular (S : SolvedPencil F M) (hc : IsClosed M)
    (ht : t ≠ 0) (hg : t⁻¹ ∉ badParameters F M) (hm : loc a (t,x) ∉ M) :
    Regular (logarithm S a) (kernel F a) (t,x) := by
  rw [loc_switch _ _ ht] at hm
  have hs := S.local_smooth (a/t) hg hm
  have he := S.local_equation (a/t) hg hm hc hs
  have ha : AnalyticAt ℂ (fun w : ℂ => t*w) x := analyticAt_const.mul analyticAt_id
  refine ⟨hs.comp x (ha.contDiffAt.restrict_scalars ℝ),?_⟩
  change planarLap ((fun v => S.localU (a/t) (t⁻¹,v)) ∘ fun w => t*w) x =
    4 * ‖kernel F a (t,x)‖^2 * Real.exp (2 * S.localU (a/t) (t⁻¹,t*x))
  rw [ConeMetric.lap_comp (hs.of_le (WithTop.coe_le_coe.mpr le_top)) ha,
    ((hasDerivAt_id' x).const_mul t).deriv,mul_one,kernel_switch _ _ _ ht,norm_mul,he]
  ring

theorem uniform_bound (h : PencilSides M) (i : Bool) (ha : point ![1,0,a] ∈ h.side (!i)) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 (0:ℂ), ∀ s, loc a (t,s) ∈ h.side i → ‖s‖ ≤ R := by
  have hc : ContinuousAt (fun q : ℂ × ℂ => point ![1,q.1,q.2]) (0,a) := by
    have hb : ContinuousAt (fun q : ℂ × ℂ => (![1,q.1,q.2] : Vec)) (0,a) := by
      apply continuousAt_pi.mpr
      intro j
      match j with
      | 0 => exact continuousAt_const
      | 1 => exact continuousAt_fst
      | 2 => exact continuousAt_snd
    exact (continuousAt_point (nonzero_of_coord (i := 0) one_ne_zero)).comp
      (f := fun q : ℂ × ℂ => (![1,q.1,q.2] : Vec)) hb
  have ho : ∀ᶠ q in 𝓝 ((0,a) : ℂ × ℂ), point ![1,q.1,q.2] ∈ h.side (!i) :=
    hc.preimage_mem_nhds ((h.opened _).mem_nhds ha)
  rw [nhds_prod_eq] at ho
  obtain ⟨u,hu,v,hv,hp⟩ := eventually_prod_iff.mp ho
  have hi : Tendsto (fun s : ℂ => s⁻¹+a) (Bornology.cobounded ℂ) (𝓝 a) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).add_const a
  let Y := {s : ℂ | ¬(s ≠ 0 ∧ v (s⁻¹+a))}
  have hy : Bornology.IsBounded Y := by
    apply Bornology.isBounded_def.mpr
    filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ),hi.eventually hv] with s hs hvs
    exact fun hn => hn ⟨hs,hvs⟩
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hy
  refine ⟨R,?_⟩
  filter_upwards [hu] with t ht s hs
  apply hR
  rintro ⟨hs₀,hv'⟩
  rw [loc_inverse t a hs₀] at hs
  exact Set.disjoint_left.mp (h.disjoint_other i) hs (hp ht hv')


variable (S : SolvedPencil F M)

private theorem lower (h : PencilSides M) (hc : point ![0,0,1] ∉ M)
    (i : Bool) (ha : point ![1,0,a] ∈ h.side (!i)) :
    ∃ m : ℝ, ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 → t⁻¹ ∉ badParameters F M →
      ∀ s, loc a (t,s) ∈ h.side i → m ≤ logarithm S a (t,s) := by
  obtain ⟨R,hR⟩ := uniform_bound h i ha
  have hM : IsClosed M := by rw [← h.boundary i]; exact isClosed_frontier
  have hk := (isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) R)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (kernel_cont F a).continuousOn
  refine ⟨-(R^2 + Real.log (max B 1)),?_⟩
  filter_upwards [hR,closedBall_mem_nhds (0:ℂ) zero_lt_one] with t hr ht' ht hg s hs
  let D := {v : ℂ | loc a (t,v) ∈ h.side i}
  have hcont : Continuous (fun v => loc a (t,v)) :=
    (loc_cont a).comp (continuous_const.prodMk continuous_id)
  have ho : IsOpen D := (h.opened i).preimage hcont
  have hout (w : ℂ) (hw : w ∈ D) : loc a (t,w) ∉ M := by
    change loc a (t,w) ∈ Mᶜ
    rw [← h.cover_other i]
    exact Or.inl hw
  have hp (w : ℂ) (hw : w ∈ D) : ‖kernel F a (t,w)‖ ≤ max B 1 :=
    (hB (t,w) ⟨ht',by simpa [mem_closedBall] using hr w hw⟩).trans (le_max_left _ _)
  have he (w : ℂ) (hw : w ∈ D) := regular S hM ht hg (hout w hw)
  have hb (p : ℂ) (hpp : p ∈ frontier D) :
      Tendsto (fun w => logarithm S a (t,w)) (𝓝[D] p) atTop := by
    have hm := hcont.frontier_preimage_subset (h.side i) hpp
    rw [h.boundary,mem_preimage,loc_switch _ _ ht] at hm
    have hu : Tendsto (fun w => t*w) (𝓝[D] p)
        (𝓝[{v | omittedPoint t⁻¹ (a/t) v ∉ M}] (t*p)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuousAt_const.mul continuousAt_id).tendsto.mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simpa only [mem_setOf_eq,← loc_switch _ _ ht] using hout w hw
    exact (S.local_blowup (a/t) hc hg hm).comp hu
  have hl := cone_log_lower (P := fun w => kernel F a (t,w)) (v := fun w => logarithm S a (t,w))
    ho (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hr hp
      (fun w hw => (he w hw).1) (fun w hw => (he w hw).2) hb s hs
  exact le_trans (by linarith only [sq_nonneg ‖s‖]) hl

theorem differential_bound (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0)
    (sides : PencilSides M) (i : Bool) (ha : point ![1,0,a] ∈ sides.side (!i))
    (hx : loc a (0,x) ∈ sides.side i) :
    ∃ K : ℝ, ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 →
      DifferentiableAt ℝ (fun w => logarithm S a (p.1,w)) p.2 ∧
        ‖fderiv ℝ (fun w => logarithm S a (p.1,w)) p.2‖ ≤ K := by
  have hm : (multiples F).Finite := hF.finite_multiple (fun _ => 0) (fun _ => 0) hs
  have hk : IsCompact (badParameters F M) := hm.isCompact.union hM.compact_values
  have hg := eventually_nhdsWithin_iff.mp (good_inverse hk)
  have hi : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), loc a p ∈ sides.side i :=
    (loc_cont a).continuousAt.preimage_mem_nhds ((sides.opened _).mem_nhds hx)
  have he := hi.and ((continuous_fst.tendsto ((0,x) : ℂ × ℂ)).eventually hg)
  obtain ⟨m,hlo⟩ := lower S sides hM.offCenter i ha
  refine gradient (m := m) (kernel_cont F a) (isolated hF hs a x) ?_ ?_
  · filter_upwards [he] with p hp ht
    apply regular S hM.compact.isClosed ht (hp.2 ht)
    change loc a p ∈ Mᶜ
    rw [← sides.cover_other i]
    exact Or.inl hp.1
  · filter_upwards [he,(continuous_fst.tendsto ((0,x) : ℂ × ℂ)).eventually hlo]
      with p hp hl ht
    exact hl ht (hp.2 ht) _ hp.1


theorem finite_change (hw : w ≠ a) (ht : t ≠ 0) :
    S.finiteLog (t,w) = logarithm S a (t,flipCoord a w) - Real.log ‖flipUnit d a w‖ := by
  have hn := sub_ne_zero.mpr hw
  have hg : (t*(w-a)⁻¹)⁻¹ + a/t = w/t := by
    rw [mul_inv_rev,inv_inv]
    simp only [div_eq_mul_inv]
    ring
  simp only [finiteLog,finiteW,logarithm,localU,flipCoord,if_neg (mul_ne_zero ht (inv_ne_zero hn)),
    flipUnit,add_sub_cancel_right,hg,mul_inv_rev,inv_inv,mul_pow,norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hn))
    (norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero ht))),inv_pow,norm_inv,Real.log_inv]
  ring

theorem center_change (hw : 1 - a*w ≠ 0) (ht : t ≠ 0) :
    S.centerLog (t,w) = logarithm S a (t,w/(1-a*w)) - Real.log ‖(1-a*w)^(d+2)‖ := by
  by_cases hn : w = 0
  · simp [hn,centerLog,logarithm,localU]
  have he : (t*(w/(1-a*w)))⁻¹ + a/t = (t*w)⁻¹ := by
    field_simp
    ring
  have he' : (t*(w/(1-a*w)))⁻¹ = (t*w)⁻¹ * (1-a*w) := by
    field_simp
  have hu := mul_ne_zero ht (div_ne_zero hn hw)
  simp only [centerLog,logarithm,localU,if_neg (mul_ne_zero ht hn),if_neg hu,flipUnit,
    add_sub_cancel_right,add_zero,sub_zero]
  rw [he,he',mul_pow,norm_mul,Real.log_mul
    (norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero (mul_ne_zero ht hn))))
    (norm_ne_zero_iff.mpr (pow_ne_zero _ hw))]
  ring

private theorem choose_side (h : PencilSides M) {p : P} (hp : p ∉ M) :
    ∃ i, p ∈ h.side i := by
  change p ∈ Mᶜ at hp
  rw [← h.cover] at hp
  exact hp.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

private theorem log_smooth {g : ℂ → ℂ} (hg : AnalyticAt ℂ g w) (hn : g w ≠ 0) :
    ContDiffAt ℝ 1 (fun v => Real.log ‖g v‖) w :=
  ((hg.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)

variable (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0)
    (sides : PencilSides M) (hsides : ∀ i, ∃ a : ℂ, point ![1,0,a] ∈ sides.side i)

include hF hM hs hsides in
theorem center_bound : GradientBound S.centerLog 0 := by
  obtain ⟨i,hi⟩ := choose_side sides hM.offCenter
  obtain ⟨a,ha⟩ := hsides (!i)
  let g (v : ℂ) := 1 - a*v
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hn : g 0 ≠ 0 := by simp [g]
  refine transfer (H := logarithm S a) (g := fun v => v / g v)
    (f := fun v => Real.log ‖g v^(d+2)‖)
    ((analyticAt_id.div hg hn).contDiffAt.restrict_scalars ℝ)
    (log_smooth (hg.pow (d+2)) (pow_ne_zero _ hn)) ?_ ?_
  · filter_upwards [hg.continuousAt.eventually_ne hn] with v hv t ht
    exact center_change S hv ht
  · apply differential_bound S hF hM hs sides i ha
    simpa [loc,lift] using hi

include hF hM hs hsides in
theorem finite_bound (w : ℂ) (hw : (finiteFamily F (fun _ => 0)).p 0 w = 0) :
    GradientBound S.finiteLog w := by
  have hm : point ![1,0,w] ∉ M := fun h => hM.distinguished _ h hw
  obtain ⟨i,hi⟩ := choose_side sides hm
  obtain ⟨a,ha⟩ := hsides (!i)
  have hn : w ≠ a := by
    intro he
    exact Set.disjoint_left.mp (sides.disjoint_other i) hi (he.symm ▸ ha)
  have hu : AnalyticAt ℂ (flipUnit d a) w := (analyticAt_id.sub analyticAt_const).pow _
  refine transfer (H := logarithm S a) ((flipCoord_hol hn).contDiffAt.restrict_scalars ℝ)
    (log_smooth hu (pow_ne_zero _ (sub_ne_zero.mpr hn))) ?_ ?_
  · filter_upwards [continuousAt_id.eventually_ne hn] with v hv t ht
    exact finite_change S hv ht
  · apply differential_bound S hF hM hs sides i ha
    rw [flipCoord,loc_inverse _ _ (inv_ne_zero (sub_ne_zero.mpr hn)),inv_inv,sub_add_cancel]
    exact hi

end Exceptional

/-- No extension hypothesis at the distinguished fiber is required for
the final residue obstruction. Its two side points suffice. -/
theorem no_estimates_of_sides (S : SolvedPencil F M)
    (hord : ∀ t, ∀ ht : t ∉ badParameters F M, S.OrdinaryEstimates t ht)
    (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0)
    (hdeg : ∀ z ∈ badParameters F M, Degeneration F M S.U (badParameters F M) z)
    (sides : PencilSides M) (hsides : ∀ i, ∃ a : ℂ, point ![1,0,a] ∈ sides.side i) :
    False :=
  S.no_estimates_of_bounds hord hF hM hs hdeg
    (Exceptional.center_bound S hF hM hs sides hsides)
    (Exceptional.finite_bound S hF hM hs sides hsides)

end Levi.ConePencil.SolvedPencil
