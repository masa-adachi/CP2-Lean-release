import Mathlib.Tactic.LinearCombination
import Levi.PencilVariation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integral traces through collisions of tangencies

Section 6 of *Hyperbolic cone metrics and the Baum–Bott sum on a pencil of lines*.
Use polar coordinates and the divergence theorem on a rectangle to integrate the
continuous remainder of the meromorphic principal parts. The resulting trace uses
only data on a fixed circle and disk. No labels are needed on a collision fiber.
-/

noncomputable section
namespace Levi.ConePencil
open Set MeasureTheory Metric Complex Filter
open scoped Real ComplexConjugate Topology

namespace PolarTrace

private def box (r : ℝ) : Set (ℝ × ℝ) := Icc (0,-π) (r,π)

private theorem restrict_box (r : ℝ) :
    volume.restrict (box r) = volume.restrict (Ioo 0 r ×ˢ Ioo (-π) π) := by
  unfold box
  rw [Icc_prod_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private def unitDir (p : ℝ × ℝ) := circleMap 0 1 p.2
private def chart (c : ℂ) (p : ℝ × ℝ) := c + p.1 * unitDir p

private theorem chart_apply (c : ℂ) (p : ℝ × ℝ) :
    chart c p = c + Complex.polarCoord.symm p := by
  simp only [chart,unitDir,circleMap_zero,ofReal_one,one_mul,Complex.polarCoord_symm_apply,
    exp_mul_I,ofReal_cos,ofReal_sin]

private theorem chart_circle (c : ℂ) (r t : ℝ) : chart c (r,t) = circleMap c r t := by
  simp [chart,unitDir,circleMap]

private theorem chart_dist (c : ℂ) (p : ℝ × ℝ) : dist (chart c p) c = |p.1| := by
  rw [chart_apply,dist_eq_norm,add_sub_cancel_left,norm_polarCoord_symm]

private theorem chart_maps (c : ℂ) (r : ℝ) : MapsTo (chart c) (box r) (closedBall c r) := by
  intro p hp
  rw [mem_closedBall,chart_dist,abs_of_nonneg hp.1.1]
  exact hp.2.1

private theorem disk_integral (c : ℂ) (r : ℝ) (G : ℂ → ℂ) :
    (∫ w in ball c r, G w) = ∫ p in box r, (p.1 : ℂ) * G (chart c p) := by
  rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ c,
    ← Complex.integral_comp_polarCoord_symm,restrict_box,polarCoord_target]
  let T : Set (ℝ × ℝ) := {p | p.1 < r}
  have ht : (Ioi 0 ×ˢ Ioo (-π) π) ∩ T = Ioo 0 r ×ˢ Ioo (-π) π := by
    ext p
    simp [T,and_assoc,and_left_comm,and_comm]
  rw [← ht, ← setIntegral_indicator (show MeasurableSet T from
      measurable_fst (measurableSet_Iio (a := r)))]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have he : c + Complex.polarCoord.symm p ∈ ball c r ↔ p ∈ T := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_polarCoord_symm,abs_of_pos hp.1]
    rfl
  by_cases h : p ∈ T
  · simp only [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h,chart_apply,real_smul]
  · simp only [Set.indicator_of_not_mem (mt he.mp h),Set.indicator_of_not_mem h,smul_zero]

private def radial (c : ℂ) (F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  p.1 * unitDir p * I * F (chart c p)

private def angular (c : ℂ) (F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -(unitDir p * F (chart c p))

private theorem unit_cont : Continuous unitDir :=
  (continuous_circleMap 0 1).comp continuous_snd

private theorem chart_cont (c : ℂ) : Continuous (chart c) :=
  continuous_const.add ((continuous_ofReal.comp continuous_fst).mul unit_cont)

private theorem transform (c : ℂ) (F : ℂ → ℂ) (p : ℝ × ℝ)
    (hd : DifferentiableAt ℝ F (chart c p)) :
    DifferentiableAt ℝ (radial c F) p ∧ DifferentiableAt ℝ (angular c F) p ∧
    fderiv ℝ (radial c F) p (1,0) + fderiv ℝ (angular c F) p (0,1) =
      (2 * I) * (p.1 * dbar F (chart c p)) := by
  have hu := (hasDerivAt_circleMap 0 1 p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have hr := ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have hw := hr.mul hu
  have hF := hd.hasFDerivAt.comp p (hw.const_add c)
  have h₁ := (hw.mul_const I).mul hF
  have h₂ := (hu.mul hF).neg
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,?_⟩
  have e₁ : fderiv ℝ (radial c F) p (1,0) =
      p.1 * unitDir p * I * fderiv ℝ F (chart c p) (unitDir p) +
      F (chart c p) * (unitDir p * I) := by
    exact (DFunLike.congr_fun h₁.fderiv (1,0)).trans (by
      simp [unitDir,chart,Function.comp_apply,smul_eq_mul,mul_comm])
  have e₂ : fderiv ℝ (angular c F) p (0,1) =
      -(unitDir p * fderiv ℝ F (chart c p) (I * (p.1 * unitDir p)) +
        F (chart c p) * (unitDir p * I)) := by
    exact (DFunLike.congr_fun h₂.fderiv (0,1)).trans (by
      simp [unitDir,chart,Function.comp_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm])
  have he := dbar_linear (fderiv ℝ F (chart c p)) (p.1 * unitDir p)
  have hs : fderiv ℝ F (chart c p) (↑p.1 * unitDir p) =
      p.1 * fderiv ℝ F (chart c p) (unitDir p) := by
    rw [← real_smul,map_smul,real_smul]
  have hn : unitDir p * conj (unitDir p) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq]
    simp [unitDir]
  rw [hs,map_mul (starRingEnd ℂ),conj_ofReal] at he
  rw [e₁,e₂,dbar]
  linear_combination unitDir p * I * he +
    (p.1 : ℂ) * I * (fderiv ℝ F (chart c p) 1 + I * fderiv ℝ F (chart c p) I) * hn -
    unitDir p * (fderiv ℝ F (chart c p) (I * (↑p.1 * unitDir p))) * I_sq

private theorem shift {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2*π)) :
    (∫ t in -π..π, f t) = ∫ t in (0 : ℝ)..(2*π), f t := by
  have he := intervalIntegral.integral_comp_add_right (a := -π) (b := 0) f (2*π)
  simp_rw [hp _,show -π + 2*π = π by ring,zero_add] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π),he,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

private theorem radial_integral {r : ℝ} {c : ℂ} {F : ℂ → ℂ} (hr : 0 < r)
    (hc : ContinuousOn F (closedBall c r)) :
    (∫ t in -π..π, radial c F (r,t)) = ∮ w in C(c,r), F w := by
  have h : ∀ t : ℝ, radial c F (r,t) = deriv (circleMap c r) t • F (circleMap c r t) := by
    intro t
    simp only [radial,chart_circle,unitDir,deriv_circleMap,circleMap_zero,ofReal_one,
      one_mul,smul_eq_mul]
  simp_rw [h]
  apply shift
  · simp_rw [deriv_circleMap,smul_eq_mul]
    apply ((continuous_circleMap 0 r).mul continuous_const).mul
    exact hc.comp_continuous (continuous_circleMap c r)
      (fun t => sphere_subset_closedBall (circleMap_mem_sphere c hr.le t))
  · intro t
    simp only [deriv_circleMap,periodic_circleMap _ _ _]

/-- The disk Green formula allows a countable exceptional set inside the disk.
Continuity of the regular part, including at those points, suffices. -/
theorem disk_green {r : ℝ} {c : ℂ} {F G : ℂ → ℂ} {s : Set ℂ} (hr : 0 < r)
    (hs : s.Countable) (hc : ContinuousOn F (closedBall c r))
    (hg : ContinuousOn G (closedBall c r))
    (hd : ∀ w ∈ ball c r, w ∉ s → DifferentiableAt ℝ F w ∧ dbar F w = G w) :
    (∮ w in C(c,r), F w) = 2 * I * ∫ w in ball c r, G w := by
  let T := (fun w => Complex.polarCoord (w-c)) '' s
  have ht : T.Countable := hs.image _
  let U := Ioo 0 r ×ˢ Ioo (-π) π
  let f := radial c F
  let g := angular c F
  have hreg (p : ℝ × ℝ) (hp : p ∈ U \ T) :
      DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ g p ∧
      fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1) = (2*I) * (p.1 * G (chart c p)) := by
    have h₁ : chart c p ∈ ball c r := by
      rw [mem_ball,chart_dist,abs_of_pos hp.1.1.1]
      exact hp.1.1.2
    have h₂ : chart c p ∉ s := by
      intro h
      apply hp.2
      refine ⟨chart c p,h,?_⟩
      simp only [chart_apply,add_sub_cancel_left]
      exact Complex.polarCoord.right_inv ⟨hp.1.1.1,hp.1.2⟩
    obtain ⟨hD,hG⟩ := hd _ h₁ h₂
    rw [← hG]
    exact transform c F p hD
  have H : (fun p => fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1)) =ᵐ[volume.restrict (box r)]
      fun p => (2*I) * (p.1 * G (chart c p)) := by
    rw [restrict_box]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo),
      ae_restrict_of_ae (ht.ae_not_mem volume)] with p hp hp'
    exact (hreg p ⟨hp,hp'⟩).2.2
  have hFC := hc.comp (chart_cont c).continuousOn (chart_maps c r)
  have hGC := hg.comp (chart_cont c).continuousOn (chart_maps c r)
  have hc₁ : ContinuousOn f (box r) :=
    (((continuous_ofReal.comp continuous_fst).mul unit_cont).mul continuous_const).continuousOn.mul hFC
  have hc₂ : ContinuousOn g (box r) := (unit_cont.continuousOn.mul hFC).neg
  have hI : IntegrableOn (fun p => (2*I) * (p.1 * G (chart c p))) (box r) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact continuousOn_const.mul ((continuous_ofReal.comp continuous_fst).continuousOn.mul hGC)
  have hab : ((0,-π) : ℝ × ℝ) ≤ (r,π) := ⟨hr.le,neg_le_self Real.pi_pos.le⟩
  have hflux := integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le
    f g (fderiv ℝ f) (fderiv ℝ g) _ _ hab T ht hc₁ hc₂
    (fun p hp => (hreg p hp).1.hasFDerivAt)
    (fun p hp => (hreg p hp).2.1.hasFDerivAt) (hI.integrable.congr H.symm)
  have hzero : ∀ t, f (0,t) = 0 := by simp [f,radial]
  have hper : ∀ t, g (t,π) = g (t,-π) := by
    intro t
    have he (a : ℂ) (b : ℝ) : circleMap a b π = circleMap a b (-π) := by
      simpa only [show -π + 2 * π = π by ring] using periodic_circleMap a b (-π)
    simp only [g,angular,chart_circle,unitDir,he]
  rw [disk_integral c r G, ← integral_const_mul, ← integral_congr_ae H,box,hflux]
  simp only [hzero,hper,sub_self,zero_add,intervalIntegral.integral_zero,sub_zero]
  exact (radial_integral hr hc).symm

end PolarTrace

/-- The contour and area terms on the right of (11), evaluated even when
some tangencies coalesce inside the circle. -/
def clusterTrace (c : ℂ) (r : ℝ) (H G : ℂ → ℂ) : ℂ :=
  (∮ w in C(c,r), H w) / (2 * π * I) - (∫ w in ball c r, G w) / π

section Poles
variable {ι : Type*} [Fintype ι] {a b : ι → ℂ} {c : ℂ} {r : ℝ}

omit [Fintype ι] in
private theorem boundary_avoids (h : ∀ j, a j ∈ ball c r) {w : ℂ}
    (hw : w ∈ sphere c r) : w ∉ Set.range a := by
  rintro ⟨j,rfl⟩
  exact (show dist (a j) c < r from h j).ne hw

omit [Fintype ι] in
private theorem pole_hol (a b : ι → ℂ) (s : Finset ι) (w : ℂ) (hw : w ∉ Set.range a) :
    DifferentiableAt ℂ (fun v => ∑ j ∈ s, b j * (v-a j)⁻¹) w := by
  apply DifferentiableAt.sum
  intro j _
  exact (((differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr
    (show w ≠ a j from fun he => hw ⟨j,he.symm⟩)))).const_mul _

omit [Fintype ι] in
private theorem pole_integral (hr : 0 < r) (h : ∀ j, a j ∈ ball c r) (b : ι → ℂ)
    (s : Finset ι) :
    (∮ w in C(c,r), ∑ j ∈ s, b j * (w-a j)⁻¹) = (∑ j ∈ s, b j) * (2 * π * I) := by
  classical
  have hi (t : Finset ι) :
      CircleIntegrable (fun v => ∑ j ∈ t, b j * (v-a j)⁻¹) c r :=
    ContinuousOn.circleIntegrable hr.le (fun w hw =>
      (pole_hol a b t w (boundary_avoids h hw)).continuousAt.continuousWithinAt)
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert j s hj ih =>
    have hj' := hi {j}
    simp only [Finset.sum_singleton] at hj'
    simp_rw [Finset.sum_insert hj]
    rw [circleIntegral.integral_add hj' (hi s),circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (h j),ih,add_mul]

/-- After removing principal parts we may use the ordinary real derivatives.
There are no distributional hypotheses or root-separation estimates. -/
theorem clusterTrace_eq {H G R : ℂ → ℂ}
    (hr : 0 < r) (h : ∀ j, a j ∈ ball c r)
    (hR : ContinuousOn R (closedBall c r)) (hg : ContinuousOn G (closedBall c r))
    (hd : ∀ w ∈ ball c r, w ∉ Set.range a → DifferentiableAt ℝ H w ∧ dbar H w = G w)
    (he : ∀ w ∈ closedBall c r, w ∉ Set.range a →
      R w = H w - ∑ j, b j * (w-a j)⁻¹) :
    clusterTrace c r H G = ∑ j, b j := by
  let P := fun w => ∑ j, b j * (w-a j)⁻¹
  have hreg (w : ℂ) (hw : w ∈ ball c r) (hn : w ∉ Set.range a) :
      DifferentiableAt ℝ R w ∧ dbar R w = G w := by
    have hP : DifferentiableAt ℂ P w := pole_hol a b _ w hn
    have hP' := hP.restrictScalars ℝ
    have he' : R =ᶠ[𝓝 w] fun v => H v - P v := by
      filter_upwards [isOpen_ball.mem_nhds hw,
        (Set.finite_range a).isClosed.isOpen_compl.mem_nhds hn] with v hv hv'
      exact he v (ball_subset_closedBall hv) hv'
    obtain ⟨hd',hb⟩ := hd w hw hn
    refine ⟨(hd'.sub hP').congr_of_eventuallyEq he',?_⟩
    rw [dbar_congr he', dbar_sub hd' hP', dbar_hol hP,hb,sub_zero]
  have hi : CircleIntegrable P c r :=
    ContinuousOn.circleIntegrable hr.le (fun w hw =>
      (pole_hol a b _ w (boundary_avoids h hw)).continuousAt.continuousWithinAt)
  have hb : EqOn H (fun w => R w + P w) (sphere c r) := by
    intro w hw
    exact (congrArg (· + P w) (he w (sphere_subset_closedBall hw) (boundary_avoids h hw))).trans
      (sub_add_cancel _ _ ) |>.symm
  unfold clusterTrace
  rw [circleIntegral.integral_congr hr.le hb,
    circleIntegral.integral_add ((hR.mono sphere_subset_closedBall).circleIntegrable hr.le) hi,
    PolarTrace.disk_green hr (Set.finite_range a).countable hR hg hreg]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold P
  rw [pole_integral hr h]
  field_simp
  ring

end Poles

/-- A regular fiber over a member of the family. Only values of H on the
outer circle and values of G on the closed disk are needed. The aggregate
B is the sum from (7), with P having exactly the listed simple roots on
this disk. U is the complex-valued inclusion of the real log density,
W its Wirtinger derivative, and the cone equation is written for W. -/
structure SimpleCluster (c : ℂ) (r : ℝ) (H G : ℂ → ℂ) (B : ℂ) where
  size : ℕ
  a : Fin size → ℂ
  P : ℂ → ℂ
  Q : ℂ → ℂ
  S : ℂ → ℂ
  W : ℂ → ℂ
  U : ℂ → ℂ
  roots : Function.Injective a
  inside : ∀ j, a j ∈ ball c r
  zeros : ∀ w ∈ closedBall c r, P w = 0 ↔ w ∈ Set.range a
  simple : ∀ j, deriv P (a j) ≠ 0
  holP : ∀ w ∈ closedBall c r, AnalyticAt ℂ P w
  holQ : ∀ w ∈ closedBall c r, DifferentiableAt ℂ Q w
  holS : ∀ w ∈ closedBall c r, DifferentiableAt ℂ S w
  diffW : ∀ w ∈ closedBall c r, DifferentiableAt ℝ W w
  cone : ∀ w ∈ closedBall c r, dbar W w = P w * conj (P w) * exp (2 * U w)
  boundary : ∀ w ∈ sphere c r, H w = traceNumerator Q S W w / P w
  area : ∀ w ∈ closedBall c r, G w = traceSource P Q S W U w
  sum : B = ∑ j, traceNumerator Q S W (a j) / deriv P (a j)

/-- Formula (11) for the sum of simple tangencies. -/
theorem SimpleCluster.equation_11 {c : ℂ} {r : ℝ} {H G : ℂ → ℂ} {B : ℂ}
    (C : SimpleCluster c r H G B) (hr : 0 < r) (hg : ContinuousOn G (closedBall c r)) :
    B = clusterTrace c r H G := by
  let N := traceNumerator C.Q C.S C.W
  let b := fun j => N (C.a j) / deriv C.P (C.a j)
  have hN (w : ℂ) (hw : w ∈ closedBall c r) : DifferentiableAt ℝ N w :=
    ((((C.holQ w hw).restrictScalars ℝ).const_mul 2).mul ((C.diffW w hw).pow 2)).sub
      ((((C.holS w hw).restrictScalars ℝ).const_mul 2).mul (C.diffW w hw))
  have hb (j : Fin C.size) : dbar N (C.a j) = 0 := by
    have hw := ball_subset_closedBall (C.inside j)
    unfold N
    rw [traceNumerator_dbar (C.holQ _ hw) (C.holS _ hw) (C.diffW _ hw) (C.cone _ hw),
      (C.zeros _ hw).mpr (Set.mem_range_self j),zero_mul]
  obtain ⟨R,hR,he⟩ := trace_regular C.a b N C.P c r C.roots C.zeros C.holP hN hb C.simple
    (fun _ => rfl)
  have hd (w : ℂ) (hw : w ∈ ball c r) (hn : w ∉ Set.range C.a) :
      DifferentiableAt ℝ (fun v => N v / C.P v) w ∧ dbar (fun v => N v / C.P v) w = G w := by
    have hw' := ball_subset_closedBall hw
    have hp := (C.holP _ hw').differentiableAt
    have hne := mt (C.zeros _ hw').mp hn
    refine ⟨?_,?_⟩
    · simpa only [div_eq_mul_inv] using (hN _ hw').mul ((hp.inv hne).restrictScalars ℝ)
    · rw [C.area _ hw']
      exact trace_dbar hp (C.holQ _ hw') (C.holS _ hw') (C.diffW _ hw') hne (C.cone _ hw')
  have ht := clusterTrace_eq hr C.inside hR hg hd he
  rw [C.sum]
  unfold clusterTrace at ht ⊢
  rw [circleIntegral.integral_congr hr.le (show EqOn H (fun w => N w / C.P w) (sphere c r)
    from C.boundary)]
  exact ht.symm

private theorem compact_param {Y : Type*} [MetricSpace Y] [MeasureSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)]
    {U : Set ℂ} (hU : IsCompact U) {K D : Set Y} (hK : IsCompact K)
    (hD : MeasurableSet D) (hDK : D ⊆ K) {A : ℂ → Y → ℂ}
    (hA : ContinuousOn (Function.uncurry A) (U ×ˢ K)) :
    ContinuousOn (fun z => ∫ w in D, A z w) U := by
  obtain ⟨M,hM⟩ := (hU.prod hK).bddAbove_image hA.norm
  intro z hz
  apply continuousWithinAt_of_dominated (bound := fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hc : ContinuousOn (A x) D := hA.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hx,hDK hw⟩)
    exact hc.aestronglyMeasurable hD
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem hD] with w hw
    exact hM (mem_image_of_mem _ (mk_mem_prod hx (hDK hw)))
  · exact integrableOn_const.mpr (Or.inr ((measure_mono hDK).trans_lt hK.measure_lt_top))
  · filter_upwards [ae_restrict_mem hD] with w hw
    have hc : ContinuousOn (fun x => A x w) U := hA.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hDK hw⟩)
    exact hc z hz

/-- Continuity of the right side of (11) on a compact parameter set. -/
theorem continuous_clusterTrace {c : ℂ} {r : ℝ} {U : Set ℂ} (hr : 0 < r)
    (hU : IsCompact U) {H G : ℂ → ℂ → ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ sphere c r))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ closedBall c r)) :
    ContinuousOn (fun z => clusterTrace c r (H z) (G z)) U := by
  have hC : ContinuousOn (fun z => ∮ w in C(c,r), H z w) U := by
    simp only [circleIntegral,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      deriv_circleMap,smul_eq_mul]
    apply compact_param hU (isCompact_Icc (a := 0) (b := 2 * π))
      measurableSet_Ioc Ioc_subset_Icc_self
    apply ContinuousOn.mul
    · exact (((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const).continuousOn
    · exact hH.comp (continuous_fst.prodMk
        ((continuous_circleMap c r).comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1,circleMap_mem_sphere c hr.le p.2⟩)
  have hA := compact_param hU (isCompact_closedBall c r) measurableSet_ball
    ball_subset_closedBall hG
  exact (hC.div_const _).sub (hA.div_const _)

/-- The regular sum converges without selecting, separating, or following
individual roots at the limiting parameter, which may lie in K. -/
theorem cluster_limit {B : ℂ → ℂ} {K : Set ℂ} {z c : ℂ} {r : ℝ} {U : Set ℂ}
    (hr : 0 < r) (hU : IsCompact U) (hu : U ∈ 𝓝 z) {H G : ℂ → ℂ → ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ sphere c r))
    (hG : ContinuousOn (Function.uncurry G) (U ×ˢ closedBall c r))
    (hs : ∀ᶠ t in 𝓝[Kᶜ] z, Nonempty (SimpleCluster c r (H t) (G t) (B t))) :
    Tendsto B (𝓝[Kᶜ] z) (𝓝 (clusterTrace c r (H z) (G z))) := by
  have ht := (continuous_clusterTrace hr hU hH hG).continuousAt hu
  refine ht.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [hs,mem_nhdsWithin_of_mem_nhds hu] with t ht' hu'
  obtain ⟨C⟩ := ht'
  exact (C.equation_11 hr (hG.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw => ⟨hu',hw⟩))).symm

/-- Local data for a cluster of surviving interior roots. Only regular
parameters require an enumeration of simple roots. -/
structure ClusterData (K : Set ℂ) (z : ℂ) where
  B : ℂ → ℂ
  c : ℂ
  r : ℝ
  U : Set ℂ
  H : ℂ → ℂ → ℂ
  G : ℂ → ℂ → ℂ
  radius : 0 < r
  compact : IsCompact U
  near : U ∈ 𝓝 z
  boundary : ContinuousOn (Function.uncurry H) (U ×ˢ sphere c r)
  area : ContinuousOn (Function.uncurry G) (U ×ˢ closedBall c r)
  regular : ∀ᶠ t in 𝓝[Kᶜ] z, Nonempty (SimpleCluster c r (H t) (G t) (B t))

theorem ClusterData.has_limit {K : Set ℂ} {z : ℂ} (D : ClusterData K z) :
    ∃ b, Tendsto D.B (𝓝[Kᶜ] z) (𝓝 b) :=
  ⟨_,cluster_limit D.radius D.compact D.near D.boundary D.area D.regular⟩

end Levi.ConePencil
