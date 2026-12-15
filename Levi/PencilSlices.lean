import Levi.PencilFiber
import Levi.PencilPole
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# From the boundary estimates to the Green formula

The smooth numerator at a simple pole is obtained by analytic division
by the first divided difference of P. Correcting the flux thus costs at
most one inverse distance in its real derivative. We combine the local
estimates on a compact set. The jumps of the derivative at the auxiliary
unit circles and at the real boundary affect only countably many points
of a generic horizontal or vertical line.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set Metric MeasureTheory Complex
open scoped ComplexConjugate

/-- Almost every axis-parallel line meets this boundary in a countable set. -/
structure Sliced (S : Set ℂ) : Prop where
  horizontal : ∀ᵐ y : ℝ, {x : ℝ | (⟨x,y⟩ : ℂ) ∈ S}.Countable
  vertical : ∀ᵐ x : ℝ, {y : ℝ | (⟨x,y⟩ : ℂ) ∈ S}.Countable

theorem Sliced.null {S : Set ℂ} (h : Sliced S) (hs : MeasurableSet S) : volume S = 0 := by
  rw [← (volume_preserving_equiv_real_prod.symm _).measure_preimage hs.nullMeasurableSet]
  apply Measure.measure_prod_null_of_ae_null (measurableEquivRealProd.symm.measurable hs)
  filter_upwards [h.vertical] with x hx
  exact hx.measure_zero volume

theorem Sliced.union {S T : Set ℂ} (hs : Sliced S) (ht : Sliced T) : Sliced (S ∪ T) where
  horizontal := by
    filter_upwards [hs.horizontal,ht.horizontal] with y hy hy' using hy.union hy'
  vertical := by
    filter_upwards [hs.vertical,ht.vertical] with x hx hx' using hx.union hx'

private theorem square_level (a c : ℝ) : {t : ℝ | (t-a)^2 = c}.Countable := by
  by_cases h : ∃ t : ℝ, (t-a)^2 = c
  · obtain ⟨u,rfl⟩ := h
    refine (show ({u,2*a-u} : Set ℝ).Finite by simp).countable.mono ?_
    intro t ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e | e
    · exact Or.inl (show t = u by linarith)
    · exact Or.inr (show t = 2*a-u by linarith)
  · exact countable_empty.mono (fun t ht => (h ⟨t,ht⟩).elim)

/-- Unit circles used for the residue corrections. -/
theorem Sliced.circle (a : ℂ) : Sliced (sphere a 1) where
  horizontal := by
    filter_upwards with y
    apply (square_level a.re (1 - (y-a.im)^2)).mono
    intro x hx
    have he := mem_sphere.mp hx
    rw [dist_eq_norm] at he
    have h := congrArg (fun u : ℝ => u^2) he
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im] at h
    change (x-a.re)^2 = _
    linarith
  vertical := by
    filter_upwards with x
    apply (square_level a.im (1 - (x-a.re)^2)).mono
    intro y hy
    have he := mem_sphere.mp hy
    rw [dist_eq_norm] at he
    have h := congrArg (fun u : ℝ => u^2) he
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im] at h
    change (y-a.im)^2 = _
    linarith

namespace SliceProof
variable {ι : Type*} [Fintype ι] {D : Set ℂ} {a : ι → ℂ} {x : ℂ} {f g : ℂ → ℂ}

def exceptional (D : Set ℂ) (a : ι → ℂ) :=
  frontier D ∪ range a ∪ ⋃ j, sphere (a j) 1

theorem sliced (h : Sliced (frontier D)) (a : ι → ℂ) : Sliced (exceptional D a) := by
  have hp : Sliced (range a) := by
    constructor
    · filter_upwards [(countable_range (fun j => (a j).im)).ae_not_mem volume] with y hy
      apply countable_empty.mono
      rintro x ⟨j,hj⟩
      exact (hy ⟨j,congrArg im hj⟩).elim
    · filter_upwards [(countable_range (fun j => (a j).re)).ae_not_mem volume] with x hx
      apply countable_empty.mono
      rintro y ⟨j,hj⟩
      exact (hx ⟨j,congrArg re hj⟩).elim
  apply (h.union hp).union
  constructor
  · filter_upwards [ae_all_iff.mpr (fun j => (Sliced.circle (a j)).horizontal)] with y hy
    exact (countable_iUnion hy).mono fun x hx => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (show (⟨x,y⟩:ℂ) ∈ ⋃ j, sphere (a j) 1 from hx)
      exact mem_iUnion.mpr ⟨j,hj⟩
  · filter_upwards [ae_all_iff.mpr (fun j => (Sliced.circle (a j)).vertical)] with x hx
    exact (countable_iUnion hx).mono fun y hy => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (show (⟨x,y⟩:ℂ) ∈ ⋃ j, sphere (a j) 1 from hy)
      exact mem_iUnion.mpr ⟨j,hj⟩

def weight (a : ι → ℂ) (w : ℂ) := 1 + ∑ j, ‖w-a j‖⁻¹

theorem weight_ge (a : ι → ℂ) (w : ℂ) : 1 ≤ weight a w :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

def Near (D : Set ℂ) (a : ι → ℂ) (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 x, w ∉ exceptional D a →
    DifferentiableAt ℝ f w ∧ ‖fderiv ℝ f w‖ ≤ C * weight a w

theorem Near.bounded {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ w in 𝓝 x, w ∉ exceptional D a →
      DifferentiableAt ℝ f w ∧ ‖fderiv ℝ f w‖ ≤ C) : Near D a f x := by
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with w hw hn
  exact ⟨(hw hn).1,(hw hn).2.trans (le_mul_of_one_le_right hC (weight_ge a w))⟩

theorem Near.add (hf : Near D a f x) (hg : Near D a g x) :
    Near D a (fun w => f w + g w) x := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hf,hg] with w hw hv hn
  obtain ⟨df,bf⟩ := hw hn
  obtain ⟨dg,bg⟩ := hv hn
  refine ⟨df.add dg,?_⟩
  rw [fderiv_add df dg,add_mul]
  exact (norm_add_le _ _).trans (add_le_add bf bg)

theorem Near.sum {p : ι → ℂ → ℂ} {s : Finset ι} (hp : ∀ j ∈ s, Near D a (p j) x) :
    Near D a (fun w => ∑ j ∈ s, p j w) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Near.bounded (C := 0) le_rfl ?_
    filter_upwards with w _
    simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

private theorem smooth_bound (hf : ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 x,
      DifferentiableAt ℝ f w ∧ ‖fderiv ℝ f w‖ ≤ C := by
  refine ⟨‖fderiv ℝ f x‖+1,by positivity,?_⟩
  filter_upwards [hf.eventually (by simp),
    (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ f x‖ < ‖fderiv ℝ f x‖+1 by linarith))] with w hw hn
  exact ⟨hw.differentiableAt le_rfl,hn.le⟩

theorem Near.smooth (hf : ContDiffAt ℝ 1 f x) : Near D a f x := by
  obtain ⟨C,hC,h⟩ := smooth_bound hf
  exact Near.bounded hC.le (h.mono fun _ hw _ => hw)

private theorem kernel_in (a b w : ℂ) (h : dist w a < 1) :
    principalPart a b =ᶠ[𝓝 w] fun v => b * ((v-a)⁻¹ - conj (v-a)) := by
  filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball a 1 from h)] with v hv
  rw [principalPart,poleKernel,if_pos (mem_ball.mp hv)]

private theorem kernel_out (a b w : ℂ) (h : 1 < dist w a) :
    principalPart a b =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [continuousAt_const.eventually_lt (continuousAt_id.dist continuousAt_const) h]
    with v hv
  change 1 < dist v a at hv
  rw [principalPart,poleKernel,if_neg (not_lt.mpr (le_of_lt hv)),mul_zero]

theorem Near.kernel (b : ℂ) (j : ι) (hx : x ≠ a j) :
    Near D a (principalPart (a j) b) x := by
  have hs : ContDiffAt ℝ 1 (fun w => w-a j) x := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ 1 (fun w => conj (w-a j)) x := conjCLE.contDiff.contDiffAt.comp x hs
  obtain ⟨C,hC,h⟩ := smooth_bound (contDiffAt_const (c := b) |>.mul
    ((hs.inv (sub_ne_zero.mpr hx)).sub hc))
  apply Near.bounded hC.le
  filter_upwards [h] with w hw hn
  have hne : dist w (a j) ≠ 1 := fun he => hn (Or.inr (mem_iUnion.mpr ⟨j,he⟩))
  rcases lt_or_gt_of_ne hne with hi|ho
  · rwa [(kernel_in _ _ _ hi).differentiableAt_iff, (kernel_in _ _ _ hi).fderiv_eq]
  · rw [(kernel_out _ _ _ ho).differentiableAt_iff, (kernel_out _ _ _ ho).fderiv_eq]
    simp [hC.le]

theorem kernel_continuous (a b : ℂ) (hx : x ≠ a) : ContinuousAt (principalPart a b) x := by
  have hc : ContinuousOn (poleKernel a) {a}ᶜ := by
    apply ContinuousOn.if
    · intro w hw
      have hs : w ∈ sphere a 1 := frontier_ball_subset_sphere hw.2
      have hn : ‖w-a‖ = 1 := by rw [← dist_eq_norm]; exact hs
      have hm : (w-a) * conj (w-a) = 1 := by rw [mul_conj',hn]; norm_num
      exact sub_eq_zero.mpr (inv_eq_of_mul_eq_one_right hm)
    · intro w hw
      exact ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hw.1) |>.sub
        (conjCLE.continuousAt.comp (continuousAt_id.sub continuousAt_const))).continuousWithinAt
    · exact continuousOn_const
  exact continuousAt_const.mul (hc.continuousAt (isOpen_compl_singleton.mem_nhds hx))

theorem global {R : ℝ} (hb : ∀ w, R < ‖w‖ → f w = 0)
    (hc : ∀ w ∉ range a, ContinuousAt f w)
    (hs : Sliced (frontier D)) (h : ∀ x, Near D a f x) : SliceBounds f a := by
  let K := exceptional D a
  have hk : Sliced K := sliced hs a
  have hd (w) (hw : w ∉ K) : DifferentiableAt ℝ f w := by
    obtain ⟨_,_,hh⟩ := h w
    exact (hh.self_of_nhds hw).1
  refine ⟨⟨R,hb⟩,hc,?_,?_,?_⟩
  · filter_upwards [hk.horizontal] with y hy
    exact hy.mono fun x hx => by_contra fun hn => hx (hd _ hn)
  · filter_upwards [hk.vertical] with x hx
    exact hx.mono fun y hy => by_contra fun hn => hy (hd _ hn)
  let P := fun S : Set ℂ => ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ S, w ∉ K →
    ‖fderiv ℝ f w‖ ≤ C * weight a w
  have hb' : P (closedBall 0 R) := by
    apply (isCompact_closedBall (0:ℂ) R).induction_on (p := P)
    · exact ⟨0,le_rfl,fun _ hw => hw.elim⟩
    · rintro S T hs ⟨C,hC,ht⟩
      exact ⟨C,hC,fun w hw => ht w (hs hw)⟩
    · rintro S T ⟨B,hB,hb⟩ ⟨C,hC,hc⟩
      refine ⟨max B C, le_max_of_le_left hB,?_⟩
      intro w hw hn
      have hw' := zero_le_one.trans (weight_ge a w)
      rcases hw with hl|hr
      · exact (hb w hl hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw')
      · exact (hc w hr hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw')
    · intro x _
      obtain ⟨C,hC,hx⟩ := h x
      exact ⟨_,mem_nhdsWithin_of_mem_nhds hx, C,hC,fun _ hw hn => (hw hn).2⟩
  obtain ⟨C,hC,hb'⟩ := hb'
  have hm : MeasurableSet K :=
    (isClosed_frontier.measurableSet.union (finite_range a).measurableSet).union
      (MeasurableSet.iUnion (fun _ => isClosed_sphere.measurableSet))
  have hn : ∀ᵐ w, w ∉ K := by rw [ae_iff]; simpa using hk.null hm
  refine ⟨C,?_⟩
  filter_upwards [hn] with w hw
  by_cases hs : ‖w‖ ≤ R
  · exact hb' w (mem_closedBall_zero_iff.mpr hs) hw
  have he : f =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id.norm (lt_of_not_ge hs)]
      with y hy using hb y hy
  rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
  exact mul_nonneg hC (zero_le_one.trans (weight_ge a w))

end SliceProof

namespace MetricFamily

def flux (F : MetricFamily) (z w : ℂ) := F.r z w * conj (F.rb z w)

/-- Data on a bounded planar component. Boundary estimates concern the
uncorrected interior flux. The smoothness of the spatial jets here
requires at most one parameter derivative. -/
structure BoundedComponent (z : ℂ) where
  family : MetricFamily
  D : Set ℂ
  openD : IsOpen D
  bounded : Bornology.IsBounded D
  boundary : Sliced (frontier D)
  interior : ∀ w ∈ D, family.Interior z w
  smoothZ : ∀ w ∈ D, ContDiffAt ℝ 1 (baseU family.U z) w
  smoothBar : ∀ w ∈ D, ContDiffAt ℝ 1 (family.rb z) w
  boundary_limit : ∀ x ∈ frontier D, Tendsto (family.flux z) (𝓝[D] x) (𝓝 0)
  boundary_derivative : ∀ x ∈ frontier D, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ w in 𝓝[D] x, ‖fderiv ℝ (family.flux z) w‖ ≤ C
  n : ℕ
  s : Fin n → ℂ → ℂ
  hol : ∀ j, AnalyticAt ℂ (s j) z
  inside : ∀ j, s j z ∈ D
  roots : ∀ j, ∀ᶠ t in 𝓝 z, family.p t (s j t) = 0
  simple : ∀ j, deriv (family.p z) (s j z) ≠ 0
  exhaustive : ∀ w ∈ D, family.p z w = 0 → ∃ j, s j z = w
  distinct : Function.Injective (fun j => s j z)

namespace BoundedComponent
open SliceProof
variable {z : ℂ} (V : BoundedComponent z)

def a (j : Fin V.n) := V.s j z
def b (j : Fin V.n) := (V.family.root (V.s j)).d z * conj ((V.family.root (V.s j)).c z)
def extFlux := V.D.indicator (V.family.flux z)

theorem corrected_eq : V.family.corrected z V.D V.s = correctedFlux V.extFlux V.a V.b := by
  funext w
  by_cases hw : w ∈ V.D <;> simp [corrected,correctedFlux,extFlux,hw,flux,a,b]

private theorem smoothP {w} (hw : w ∈ V.D) : AnalyticAt ℂ (V.family.p z) w :=
  (V.interior w hw).holP.comp (analyticAt_const.prod analyticAt_id)

private theorem smoothQ {w} (hw : w ∈ V.D) : AnalyticAt ℂ (V.family.q z) w :=
  (V.interior w hw).holQ.comp (analyticAt_const.prod analyticAt_id)

private theorem smoothCurl {w} (hw : w ∈ V.D) : AnalyticAt ℂ (V.family.curl z) w := by
  have hp := (V.interior w hw).holP
  have H := ((ContinuousLinearMap.apply ℂ ℂ (1,0)).analyticAt _).comp hp.fderiv
  have ha : AnalyticAt ℂ (fun y => deriv (fun t => V.family.P (t,y)) z) w := by
    apply (H.comp (f := fun y => (z,y)) (analyticAt_const.prod analyticAt_id)).congr
    filter_upwards [V.openD.mem_nhds hw] with y hy
    exact ((V.interior y hy).holP.differentiableAt.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z y))).deriv.symm
  exact ha.sub (V.smoothQ hw).deriv

private def numerator (w : ℂ) :=
  V.family.p z w * baseU V.family.U z w - V.family.q z w * fiberU V.family.U z w +
  V.family.curl z w / 2

private theorem numerator_C1 {w} (hw : w ∈ V.D) : ContDiffAt ℝ 1 V.numerator w := by
  have hW : ContDiffAt ℝ 1 (fiberU V.family.U z) w :=
    (V.interior w hw).gradient.smooth.comp w (contDiffAt_const.prodMk contDiffAt_id)
  exact ((((V.smoothP hw).contDiffAt.restrict_scalars ℝ).mul (V.smoothZ w hw)).sub
    (((V.smoothQ hw).contDiffAt.restrict_scalars ℝ).mul hW)).add
    (((V.smoothCurl hw).contDiffAt.restrict_scalars ℝ).div_const 2)

private theorem ratio {w} (hp : V.family.p z w ≠ 0) :
    V.family.r z w = V.numerator w / V.family.p z w := by
  unfold r variation numerator
  field_simp
  ring

private theorem interior_C1 {w} (hw : w ∈ V.D) (hn : w ∉ range V.a) :
    ContDiffAt ℝ 1 (V.family.flux z) w := by
  have hp : V.family.p z w ≠ 0 := fun h => hn (V.exhaustive w hw h)
  have hr : ContDiffAt ℝ 1 (V.family.r z) w := by
    apply ((V.numerator_C1 hw).mul (((V.smoothP hw).contDiffAt.restrict_scalars ℝ).inv hp)).congr_of_eventuallyEq
    filter_upwards [(V.smoothP hw).continuousAt.eventually_ne hp] with v hv
    rw [V.ratio hv,div_eq_mul_inv]
  exact hr.mul (conjCLE.contDiff.contDiffAt.comp w (V.smoothBar w hw))

private theorem ext_inside {w} (hw : w ∈ V.D) :
    V.extFlux =ᶠ[𝓝 w] V.family.flux z := by
  filter_upwards [V.openD.mem_nhds hw] with v hv using indicator_of_mem hv _

private theorem ext_outside {w} (hw : w ∉ closure V.D) :
    V.extFlux =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hw] with v hv
  exact indicator_of_not_mem (fun h => hv (subset_closure h)) _

private theorem ext_continuous {w} (hn : w ∉ range V.a) : ContinuousAt V.extFlux w := by
  by_cases hw : w ∈ V.D
  · exact (V.interior_C1 hw hn).continuousAt.congr (V.ext_inside hw).symm
  by_cases hc : w ∈ closure V.D
  · have hf : w ∈ frontier V.D := ⟨hc,fun h => hw (interior_subset h)⟩
    rw [ContinuousAt,show V.extFlux w = 0 from indicator_of_not_mem hw _]
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (V.boundary_limit w hf) ε hε)] with v hv
    by_cases hi : v ∈ V.D
    · rw [extFlux, indicator_of_mem hi]
      exact hv hi
    · simpa [extFlux,hi]
  exact (continuousAt_const (y := (0:ℂ))).congr (V.ext_outside hc).symm

private theorem ext_diff {w} (hn : w ∉ exceptional V.D V.a) :
    DifferentiableAt ℝ V.extFlux w := by
  by_cases hw : w ∈ V.D
  · rw [(V.ext_inside hw).differentiableAt_iff]
    exact (V.interior_C1 hw (fun h => hn (Or.inl (Or.inr h)))).differentiableAt le_rfl
  have hc : w ∉ closure V.D := fun h =>
    hn (Or.inl (Or.inl ⟨h,fun hi => hw (interior_subset hi)⟩))
  rw [(V.ext_outside hc).differentiableAt_iff]
  exact differentiableAt_const _

private theorem ext_near {x} (hn : x ∉ range V.a) : Near V.D V.a V.extFlux x := by
  by_cases hx : x ∈ V.D
  · exact Near.smooth ((V.interior_C1 hx hn).congr_of_eventuallyEq (V.ext_inside hx))
  by_cases hc : x ∈ closure V.D
  · obtain ⟨C,hC,h⟩ := V.boundary_derivative x ⟨hc,fun hi => hx (interior_subset hi)⟩
    apply Near.bounded hC
    filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw hgood
    refine ⟨V.ext_diff hgood,?_⟩
    by_cases hi : w ∈ V.D
    · rw [(V.ext_inside hi).fderiv_eq]
      exact hw hi
    have hcl : w ∉ closure V.D := fun hg =>
      hgood (Or.inl (Or.inl ⟨hg,fun h => hi (interior_subset h)⟩))
    rw [(V.ext_outside hcl).fderiv_eq]
    simp [hC]
  exact Near.smooth (contDiffAt_const.congr_of_eventuallyEq (V.ext_outside hc))

/-- Analytic division of the simple zero produces a regular numerator.
The value is the negative of the coefficient used for Green's correction. -/
theorem simple_numerator (j : Fin V.n) :
    ∃ N : ℂ → ℂ, ContDiffAt ℝ 1 N (V.a j) ∧
      -N (V.a j) = V.b j ∧ V.extFlux =ᶠ[𝓝[≠] V.a j] fun w => N w / (w-V.a j) := by
  let p := V.family.p z
  let A := V.a j
  have hw : A ∈ V.D := V.inside j
  have hp : p A = 0 := (V.roots j).self_of_nhds
  have hd : deriv p A ≠ 0 := V.simple j
  let P := dslope p A
  have hP : AnalyticAt ℂ P A := by
    have h : DifferentiableOn ℂ P V.D :=
      (Complex.differentiableOn_dslope (V.openD.mem_nhds hw)).mpr
        (fun w hw => (V.smoothP hw).differentiableAt.differentiableWithinAt)
    exact h.analyticAt (V.openD.mem_nhds hw)
  have h0 : P A ≠ 0 := by rwa [show P A = deriv p A from dslope_same p A]
  let N := fun w => V.numerator w * (P w)⁻¹ * conj (V.family.rb z w)
  have hN : ContDiffAt ℝ 1 N A :=
    ((V.numerator_C1 hw).mul ((hP.contDiffAt.restrict_scalars ℝ).inv h0)).mul
      (conjCLE.contDiff.contDiffAt.comp A (V.smoothBar A hw))
  refine ⟨N,hN,?_,?_⟩
  · have hc : V.family.rb z A = (V.family.root (V.s j)).c z := by
      unfold rb regularBar
      rw [show V.family.p z A = 0 from hp,map_zero,mul_zero,zero_mul,sub_zero]
      exact (V.interior A hw).equation.mixed
    change -(V.numerator A * (P A)⁻¹ * conj (V.family.rb z A)) = _
    rw [hc,show P A = deriv p A from dslope_same p A]
    unfold numerator
    rw [show V.family.p z A = 0 from hp]
    change -( (0 * _ - _ * _ + _ / 2) * _ * _) =
      ((V.family.q z A * fiberU V.family.U z A - V.family.curl z A / 2) / deriv p A) *
        conj ((V.family.root (V.s j)).c z)
    ring
  filter_upwards [self_mem_nhdsWithin,(V.ext_inside hw).filter_mono nhdsWithin_le_nhds,
    (hP.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds] with w hn he hn'
  have hne : w-A ≠ 0 := sub_ne_zero.mpr hn
  have heq : p w = (w-A) * P w := by
    simpa only [hp,sub_zero,smul_eq_mul] using (sub_smul_dslope p A w).symm
  have hpw : p w ≠ 0 := by rw [heq]; exact mul_ne_zero hne hn'
  rw [he, flux,V.ratio hpw]
  change V.numerator w / p w * _ = (V.numerator w * (P w)⁻¹ * _) / (w-A)
  rw [heq,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem near_pole (j : Fin V.n) :
    Near V.D V.a (fun w => V.extFlux w + principalPart (V.a j) (V.b j) w) (V.a j) := by
  obtain ⟨N,hN,h0,he⟩ := V.simple_numerator j
  obtain ⟨C,hC,h⟩ := principalPart_bound hN he
  rw [h0] at h
  refine ⟨C,hC.le,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw hn
  have hne : w ≠ V.a j := fun hh => hn (Or.inl (Or.inr ⟨j,hh.symm⟩))
  obtain ⟨_,_,hk⟩ := Near.kernel (D := V.D) (V.b j) j hne
  refine ⟨(V.ext_diff hn).add (hk.self_of_nhds hn).1,?_⟩
  refine (hw hne).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (Finset.single_le_sum (f := fun i => ‖w-V.a i‖⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

private theorem near_all (x : ℂ) : Near V.D V.a (correctedFlux V.extFlux V.a V.b) x := by
  by_cases hx : x ∈ range V.a
  · obtain ⟨j,rfl⟩ := hx
    let q := fun i => principalPart (V.a i) (V.b i)
    have hs : Near V.D V.a (fun w => ∑ i ∈ Finset.univ.erase j, q i w) (V.a j) :=
      Near.sum fun i hi => Near.kernel _ i (fun he => (Finset.mem_erase.mp hi).1 (V.distinct he).symm)
    have he : correctedFlux V.extFlux V.a V.b = fun w =>
        V.extFlux w + q j w + ∑ i ∈ Finset.univ.erase j, q i w := by
      funext w
      rw [add_assoc,Finset.add_sum_erase _ (fun i => q i w) (Finset.mem_univ j)]
      rfl
    rw [he]
    exact (V.near_pole j).add hs
  exact (V.ext_near hx).add (Near.sum (p := fun i => principalPart (V.a i) (V.b i))
    (fun i _ => Near.kernel _ _ (fun he => hx ⟨i,he.symm⟩)))

theorem bounds : SliceBounds (V.family.corrected z V.D V.s) V.a := by
  rw [V.corrected_eq]
  obtain ⟨R,hR,h⟩ := V.bounded.exists_pos_norm_lt
  apply SliceProof.global (R := R+1) _ _ V.boundary V.near_all
  · intro w hw
    have hn : w ∉ V.D := fun hh => by linarith [h w hh]
    rw [correctedFlux,extFlux,indicator_of_not_mem hn,zero_add]
    apply Finset.sum_eq_zero
    intro j _
    have ha : ‖V.a j‖ < R := h _ (V.inside j)
    have ho : 1 < dist w (V.a j) := by rw [dist_eq_norm]; linarith [norm_sub_norm_le w (V.a j)]
    exact (kernel_out _ _ _ ho).self_of_nhds
  · intro w hw
    apply (V.ext_continuous hw).add
    exact tendsto_finset_sum Finset.univ (fun i _ =>
      (kernel_continuous (V.a i) (V.b i) (x := w) (fun he => hw ⟨i,he.symm⟩)).tendsto)

/-- Construct the analytic data consumed by the positive variation identity. -/
def toComponent : Component z where
  family := V.family
  D := V.D
  openD := V.openD
  nullBoundary := V.boundary.null isClosed_frontier.measurableSet
  interior := V.interior
  n := V.n
  s := V.s
  hol := V.hol
  inside := V.inside
  roots := V.roots
  simple := V.simple
  exhaustive := V.exhaustive
  distinct := V.distinct
  bounds := V.bounds

end BoundedComponent
end MetricFamily
end Levi.ConePencil

namespace Levi.ConePencil.Sliced
open MeasureTheory Set Filter Topology Complex

/-- A coordinate may be constant on the whole arc. Excluding its value
at the initial parameter also covers this exceptional case. -/
private theorem finite_fiber {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f (Icc 0 1))
    {b : ℝ} (hb : b ≠ f 0) : {t ∈ Icc 0 1 | f t = b}.Finite := by
  let S := {t | f t ≠ b}
  have hd : S ∈ codiscreteWithin (Icc (0:ℝ) 1) := by
    rcases h.eqOn_or_eventually_ne_of_preconnected
        (analyticOnNhd_const (v := b)) isPreconnected_Icc with he | he
    · exact (hb (he (left_mem_Icc.mpr zero_le_one)).symm).elim
    exact he
  let T := Icc (0:ℝ) 1 \ S
  have ht : (Icc (0:ℝ) 1 ∩ T).Finite := by
    apply (isCompact_Icc (a := (0:ℝ)) (b := 1)).induction_on (p := fun s => (s ∩ T).Finite)
    · simp
    · exact fun _ _ h hf => hf.subset (inter_subset_inter h Subset.rfl)
    · intro s t hs ht'
      rw [union_inter_distrib_right]
      exact hs.union ht'
    · intro x hx
      obtain ⟨U,hu,hU⟩ := codiscreteWithin_iff_locallyFiniteComplementWithin.mp hd x hx
      exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,hU⟩
  exact ht.subset fun x hx => ⟨hx.1,hx.1,fun hn => hn hx.2⟩

/-- A real analytic arc meets almost every horizontal and vertical line
in finitely many points. An injective parametrization is unnecessary. -/
theorem arc {γ : ℝ → ℂ} (h : AnalyticOnNhd ℝ γ (Icc 0 1)) :
    Sliced (γ '' Icc 0 1) where
  horizontal := by
    have hi : AnalyticOnNhd ℝ (fun t => (γ t).im) (Icc 0 1) :=
      fun x hx => (imCLM.analyticAt _).comp (h x hx)
    filter_upwards [(countable_singleton (γ 0).im).ae_not_mem volume] with y hy
    apply ((finite_fiber hi (b := y) hy).image (fun t => (γ t).re)).countable.mono
    rintro x ⟨t,ht,he⟩
    exact ⟨t,⟨ht,congrArg im he⟩,congrArg re he⟩
  vertical := by
    have hr : AnalyticOnNhd ℝ (fun t => (γ t).re) (Icc 0 1) :=
      fun x hx => (reCLM.analyticAt _).comp (h x hx)
    filter_upwards [(countable_singleton (γ 0).re).ae_not_mem volume] with x hx
    apply ((finite_fiber hr (b := x) hx).image (fun t => (γ t).im)).countable.mono
    rintro y ⟨t,ht,he⟩
    exact ⟨t,⟨ht,congrArg re he⟩,congrArg im he⟩

/-- In particular, one can supply analytic boundary parametrizations
instead of any measure-theoretic hypothesis in `BoundedComponent`. -/
theorem of_arcs {ι : Type*} [Countable ι] {γ : ι → ℝ → ℂ} {S : Set ℂ}
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (Icc 0 1))
    (hs : S ⊆ ⋃ i, γ i '' Icc 0 1) : Sliced S where
  horizontal := by
    filter_upwards [ae_all_iff.mpr (fun j => (arc (hγ j)).horizontal)] with y hy
    apply (countable_iUnion hy).mono
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
    exact mem_iUnion.mpr ⟨j,hj⟩
  vertical := by
    filter_upwards [ae_all_iff.mpr (fun j => (arc (hγ j)).vertical)] with x hx
    apply (countable_iUnion hx).mono
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hy)
    exact mem_iUnion.mpr ⟨j,hj⟩

end Levi.ConePencil.Sliced

namespace Levi.ConePencil.MetricFamily
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

variable {F : MetricFamily} {D : Set ℂ} {z x : ℂ}

/-- Rescaled interior bounds on a transported collar, in a bounded
fiber chart. The first bound is (5), the other two are the first and
second derivative bounds in the rescaled coordinates. -/
structure Collar (F : MetricFamily) (z x : ℂ) (D : Set ℂ) where
  y : ℂ → ℝ
  height_limit : Tendsto y (𝓝[D] x) (𝓝 0)
  C : ℝ
  nonneg : 0 ≤ C
  estimates : ∀ᶠ w in 𝓝[D] x, 0 < y w ∧ ‖F.r z w‖ ≤ C * y w ∧
    ‖fderiv ℝ (F.r z) w‖ ≤ C ∧ ‖fderiv ℝ (F.rb z) w‖ ≤ C / y w

private theorem bar_le_deriv (f : ℂ → ℂ) (w : ℂ) :
    ‖dbar f w‖ ≤ ‖fderiv ℝ f w‖ := by
  unfold dbar
  rw [norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ zero_lt_two).mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul,mul_two]
  exact add_le_add (by simpa using (fderiv ℝ f w).le_opNorm 1)
    (by simpa using (fderiv ℝ f w).le_opNorm I)

private theorem flux_deriv_le {w : ℂ} (hr : DifferentiableAt ℝ (F.r z) w)
    (hb : DifferentiableAt ℝ (F.rb z) w) :
    ‖fderiv ℝ (F.flux z) w‖ ≤
      ‖F.r z w‖ * ‖fderiv ℝ (F.rb z) w‖ + ‖F.rb z w‖ * ‖fderiv ℝ (F.r z) w‖ := by
  have hd := hr.hasFDerivAt.mul (conjCLE.hasFDerivAt.comp w hb.hasFDerivAt)
  simp only [Function.comp_apply, conjCLE_apply] at hd
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  unfold flux
  rw [hd.fderiv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply, add_mul]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,ContinuousLinearEquiv.coe_coe,conjCLE_apply,Function.comp_apply,
    norm_conj, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((fderiv ℝ (F.rb z) w).le_opNorm v) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((fderiv ℝ (F.r z) w).le_opNorm v) (norm_nonneg _))

/-- The product tends to zero at the boundary, while its first
derivative stays bounded despite possible inverse-height growth in Dr̄. -/
theorem Collar.flux_bounds (H : Collar F z x D) (hi : ∀ w ∈ D, F.Interior z w)
    (hp : ∀ᶠ w in 𝓝[D] x, F.p z w ≠ 0) :
    Tendsto (F.flux z) (𝓝[D] x) (𝓝 0) ∧
      ∀ᶠ w in 𝓝[D] x, ‖fderiv ℝ (F.flux z) w‖ ≤ 2 * H.C ^ 2 := by
  have hc := H.nonneg
  have h : ∀ᶠ w in 𝓝[D] x, ‖F.flux z w‖ ≤ H.C * H.y w * H.C ∧
      ‖fderiv ℝ (F.flux z) w‖ ≤ 2 * H.C ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,hp,H.estimates] with w hw hn h
    obtain ⟨hy,hr,hdr,hdb⟩ := h
    obtain ⟨dr,db,he,_⟩ := (hi w hw).equation.equation_6 hn
    have hb : ‖F.rb z w‖ ≤ H.C := by
      rw [← he]
      exact (bar_le_deriv _ _).trans hdr
    constructor
    · rw [flux,norm_mul,norm_conj]
      exact mul_le_mul hr hb (norm_nonneg _) (by positivity)
    apply (flux_deriv_le dr db).trans
    apply (add_le_add (mul_le_mul hr hdb (norm_nonneg _) (by positivity))
      (mul_le_mul hb hdr (norm_nonneg _) hc)).trans_eq
    field_simp
    ring
  refine ⟨squeeze_zero_norm' (h.mono fun _ hw => hw.1) ?_, h.mono fun _ hw => hw.2⟩
  simpa using (H.height_limit.const_mul H.C).mul_const H.C

/-- Building an actual component only requires estimates on the
uncorrected fields and the geometric data of the root branches. -/
def BoundedComponent.of_collars (F : MetricFamily) (z : ℂ) (D : Set ℂ)
    (openD : IsOpen D) (bounded : Bornology.IsBounded D) (boundary : Sliced (frontier D))
    (interior : ∀ w ∈ D, F.Interior z w)
    (smoothZ : ∀ w ∈ D, ContDiffAt ℝ 1 (baseU F.U z) w)
    (smoothBar : ∀ w ∈ D, ContDiffAt ℝ 1 (F.rb z) w)
    (collar : ∀ x ∈ frontier D, Collar F z x D)
    {n : ℕ} (s : Fin n → ℂ → ℂ) (hol : ∀ j, AnalyticAt ℂ (s j) z)
    (inside : ∀ j, s j z ∈ D) (roots : ∀ j, ∀ᶠ t in 𝓝 z, F.p t (s j t) = 0)
    (simple : ∀ j, deriv (F.p z) (s j z) ≠ 0)
    (exhaustive : ∀ w ∈ D, F.p z w = 0 → ∃ j, s j z = w)
    (distinct : Function.Injective (fun j => s j z)) : BoundedComponent z := by
  have hp (x) (hx : x ∈ frontier D) : ∀ᶠ w in 𝓝[D] x, F.p z w ≠ 0 := by
    let a := fun j => s j z
    have hn : x ∉ range a := by
      rintro ⟨j,rfl⟩
      exact hx.2 (openD.interior_eq.symm ▸ inside j)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((finite_range a).isClosed.isOpen_compl.mem_nhds hn)] with w hw h
    exact fun he => h (exhaustive w hw he)
  exact ⟨F,D,openD,bounded,boundary,interior,smoothZ,smoothBar,
    fun x hx => ((collar x hx).flux_bounds interior (hp x hx)).1,
    fun x hx => ⟨2 * (collar x hx).C ^ 2,by positivity,
      ((collar x hx).flux_bounds interior (hp x hx)).2⟩,
    n,s,hol,inside,roots,simple,exhaustive,distinct⟩

end Levi.ConePencil.MetricFamily
