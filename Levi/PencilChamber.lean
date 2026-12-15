import Levi.PencilQuotients
import Levi.PencilRawPiece

/-!
# From chamber estimates to the regularity used in the variation formula

The real line derivatives of the metric solve the linearized problem.
This identifies them as smooth functions of the fiber variable, without
postulating any second derivative in the parameter. The mixed regularity
for the spatial Wirtinger derivative is assembled from the corresponding
estimates on two real derivatives.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Set Filter Topology Levi.Transverse MovingLimits
open scoped ContDiff

variable {z w e : ℂ} {W : Set (ℂ × ℂ)} {U : ℂ → ℂ → ℝ} {D : Set ℂ} {c g : ℂ → ℝ}

/-- The scalar line derivative itself solves the linearized boundary
value problem. The identification holds on the entire reference fiber. -/
theorem QuotientBounds.limit (Q : QuotientBounds U z e D c g)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    Linearized D c g (fun w => lineDeriv ℝ (fun t => U t w) z e) := by
  obtain ⟨p,hp⟩ := ((𝓝 z) ×ˢ (𝓝[≠] (0:ℝ))).exists_seq_tendsto
  obtain ⟨σ,u,hσ,hu,hv⟩ := Q.jets ho hp
  let f := fun w => lineDeriv ℝ (fun t => U t w) z e
  have he : EqOn f u D := by
    intro x hx
    have hl := ((Q.control ho).atPoint ho hb hx).line.2.comp (hp.comp hσ.tendsto_atTop)
    exact tendsto_nhds_unique hl ((hv x hx _ tendsto_const_nhds).1)
  have hl (x) (hx : x ∈ D) : f =ᶠ[𝓝 x] u := by
    filter_upwards [ho.mem_nhds hx] with a ha using he ha
  refine ⟨fun x hx => (hu.smooth x hx).congr_of_eventuallyEq (hl x hx),?_,?_⟩
  · intro x hx
    change planarLap f x - c x * f x = g x
    rw [planarLap_congr (hl x hx),he hx,hu.equation x hx]
  · intro x hx
    apply (hu.trace x hx).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (he hy).symm

theorem ChamberBounds.smooth_line (H : ChamberBounds U W) (hw : (z,w) ∈ W)
    (he : e ∈ ({1,I} : Set ℂ)) :
    ContDiffAt ℝ ∞ (fun a => lineDeriv ℝ (fun t => U t a) z e) w := by
  obtain ⟨D,c,g,ho,hb,h,Q⟩ := H.estimates _ hw e he
  exact (Q.limit ho hb).smooth w h

private theorem wir_real {u : ℂ → ℝ} (h : DifferentiableAt ℝ u z) :
    dz (fun t => (u t : ℂ)) z =
      (ofReal (lineDeriv ℝ u z 1) - I * ofReal (lineDeriv ℝ u z I)) / 2 := by
  change dz (ofRealCLM ∘ u) z = _
  rw [dz,(ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv,
    h.lineDeriv_eq_fderiv,h.lineDeriv_eq_fderiv]
  rfl

/-- The base derivative is smooth in space by the scalar argument. -/
theorem ChamberBounds.smooth_base (H : ChamberBounds U W) (ho : IsOpen W)
    (hw : (z,w) ∈ W) : ContDiffAt ℝ ∞ (baseU (Function.uncurry U) z) w := by
  have hs (e) (he : e ∈ ({1,I} : Set ℂ)) :=
    ofRealCLM.contDiff.contDiffAt.comp w (H.smooth_line hw he)
  apply (((hs 1 (by simp)).sub ((hs I (by simp)).const_smul I)).div_const 2).congr_of_eventuallyEq
  have ht : Tendsto (fun a => (z,a)) (𝓝 w) (𝓝 (z,w)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (ho.mem_nhds hw)] with a ha
  have ht' : DifferentiableAt ℝ (fun t : ℂ => (t,a)) z :=
    differentiableAt_id.prodMk (differentiableAt_const a)
  have hu : DifferentiableAt ℝ (fun x : ℂ × ℂ => U x.1 x.2) (z,a) :=
    (((H.scalar ho).C1 ho).contDiffAt (ho.mem_nhds ha)).differentiableAt le_rfl
  exact wir_real (u := fun t => U t a) (hu.comp (g := fun x : ℂ × ℂ => U x.1 x.2) z ht')

private theorem MixedRegular.combine {f g h : ℂ × ℂ → ℂ}
    (hf : MixedRegular f z w) (hg : MixedRegular g z w)
    (he : h =ᶠ[𝓝 (z,w)] fun x => (f x - I * g x) / 2) : MixedRegular h z w := by
  refine ⟨((hf.smooth.sub (hg.smooth.const_smul I)).div_const 2).congr_of_eventuallyEq he,?_⟩
  apply ((hf.vertical.sub (hg.vertical.const_smul I)).const_smul
    ((2:ℂ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [hf.smooth.eventually (by simp),hg.smooth.eventually (by simp),
    he.eventually_nhds] with x hx hy he'
  have ht : DifferentiableAt ℝ (fun v => (x.1,v)) x.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have ha := (hx.differentiableAt le_rfl).comp x.2 ht
  have hb := (hy.differentiableAt le_rfl).comp x.2 ht
  have hh : (fun v => h (x.1,v)) =ᶠ[𝓝 x.2] fun v => (f (x.1,v) - I * g (x.1,v)) * (2:ℂ)⁻¹ := by
    filter_upwards [ht.continuousAt.eventually he'] with v hv
    exact hv.trans (div_eq_mul_inv _ _)
  rw [hh.fderiv_eq]
  exact ((ha.hasFDerivAt.sub (hb.hasFDerivAt.const_mul I)).mul_const ((2:ℂ)⁻¹)).fderiv

/-- Variant using the compactness of the second spatial derivatives
at moving points. Their limiting values may be read from spatial jets
of the scalar linearized solution. This formulation imposes no collar
decay on quotients of spatial derivatives. -/
theorem ChamberBounds.mixed_gradient_of_second (H : ChamberBounds U W) (ho : IsOpen W)
    (hw : (z,w) ∈ W)
    (h : ∀ a ∈ ({1,I} : Set ℂ), ∀ b ∈ ({1,I} : Set ℂ),
      Estimates (directional (directional U a) b) W) :
    MixedRegular (fun x => fiberU (Function.uncurry U) x.1 x.2) z w := by
  have hm (a) (ha : a ∈ ({1,I} : Set ℂ)) :=
    MovingLimits.mixed_regular ho (H.first a ha) (h a ha 1 (by simp)) (h a ha I (by simp)) hw
  apply (hm 1 (by simp)).combine (hm I (by simp))
  filter_upwards [ho.mem_nhds hw] with x hx
  have hd := (H.fiber x hx).differentiableAt (by simp)
  have he := wir_real hd
  rw [hd.lineDeriv_eq_fderiv,hd.lineDeriv_eq_fderiv] at he
  exact he

/-- Combine the two real spatial derivatives of the reduced density. -/
theorem ChamberBounds.mixed_gradient (H : ChamberBounds U W) (ho : IsOpen W)
    (hw : (z,w) ∈ W) (hx : ChamberBounds (directional U 1) W)
    (hy : ChamberBounds (directional U I) W) :
    MixedRegular (fun x => fiberU (Function.uncurry U) x.1 x.2) z w := by
  apply H.mixed_gradient_of_second ho hw
  intro a ha b hb
  rcases ha with h | h
  · exact (show a = 1 from h).symm ▸ hx.first b hb
  exact (show a = I from h).symm ▸ hy.first b hb

namespace MetricFamily

/-- Chamber estimates on an open product chart. The pointwise curvature
identity is imposed on the reduced density, including at the divisor. -/
structure ChamberData (F : MetricFamily) (W : Set (ℂ × ℂ)) : Prop where
  opened : IsOpen W
  holP : ∀ x ∈ W, AnalyticAt ℂ F.P x
  holQ : ∀ x ∈ W, AnalyticAt ℂ F.Q x
  curvature : ∀ x ∈ W, planarLap (fun v => F.U (x.1,v)) x.2 =
    4 * ‖F.P x‖ ^ 2 * Real.exp (2 * F.U x)
  scalar : ChamberBounds (Function.curry F.U) W
  first : ∀ a ∈ ({1,I} : Set ℂ), ChamberBounds (directional (Function.curry F.U) a) W

/-- The pointwise version needs the curvature equation only along the
base slice, and second-jet moving limits suffice for the mixed derivative. -/
theorem Interior.of_second {F : MetricFamily} (ho : IsOpen W) (h : (z,w) ∈ W)
    (hp : AnalyticAt ℂ F.P (z,w)) (hq : AnalyticAt ℂ F.Q (z,w))
    (he : ∀ᶠ t in 𝓝 z, planarLap (fun v => F.U (t,v)) w =
      4 * ‖F.P (t,w)‖ ^ 2 * Real.exp (2 * F.U (t,w)))
    (H : ChamberBounds (Function.curry F.U) W)
    (hj : ∀ a ∈ ({1,I} : Set ℂ), ∀ b ∈ ({1,I} : Set ℂ),
      Estimates (directional (directional (Function.curry F.U) a) b) W) :
    F.Interior z w := by
  refine ⟨hp,hq,H.mixed_regular ho h,H.mixed_gradient_of_second ho h hj,?_⟩
  have ht : Tendsto (fun t => (t,w)) (𝓝 z) (𝓝 (z,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (ho.mem_nhds h),he] with t ht' he'
  exact ⟨(H.fiber _ ht').of_le (WithTop.coe_le_coe.mpr le_top),he'⟩

namespace ChamberData
variable {F : MetricFamily} (H : ChamberData F W)
include H

theorem smoothU (h : (z,w) ∈ W) : ContDiffAt ℝ ∞ (fun v => F.U (z,v)) w :=
  H.scalar.fiber _ h

theorem smoothZ (h : (z,w) ∈ W) : ContDiffAt ℝ ∞ (baseU F.U z) w :=
  H.scalar.smooth_base H.opened h

theorem interior (h : (z,w) ∈ W) : F.Interior z w := by
  refine ⟨H.holP _ h,H.holQ _ h,H.scalar.mixed_regular H.opened h,
    H.scalar.mixed_gradient H.opened h (H.first 1 (by simp)) (H.first I (by simp)),?_⟩
  have ht : Tendsto (fun t => (t,w)) (𝓝 z) (𝓝 (z,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (H.opened.mem_nhds h)] with t ht'
  exact ⟨(H.smoothU ht').of_le (WithTop.coe_le_coe.mpr le_top),H.curvature _ ht'⟩

end ChamberData

/-- Assemble a bounded piece using chamber estimates in possibly
different neighborhoods of its interior points. The two size estimates
near the real boundary and the simple-root geometry remain inputs. -/
def RawPiece.of_chambers (F : MetricFamily) (z : ℂ) (D : Set ℂ)
    (openD : IsOpen D) (bounded : Bornology.IsBounded D) (boundary : Sliced (frontier D))
    (chambers : ∀ w ∈ D, ∃ W, (z,w) ∈ W ∧ F.ChamberData W)
    (control : ∀ x ∈ frontier D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝[D] x,
      |Real.log (Metric.infDist v Dᶜ) + Real.log (F.ρ z v)| ≤ C ∧
      ‖F.r z v‖ ≤ C * Metric.infDist v Dᶜ)
    (holP : ∀ w ∈ frontier D, AnalyticAt ℂ F.P (z,w))
    (noBoundary : ∀ w ∈ frontier D, F.p z w ≠ 0)
    (simple : ∀ w ∈ D, F.p z w = 0 → deriv (F.p z) w ≠ 0) : RawPiece z where
  family := F
  D := D
  openD := openD
  bounded := bounded
  boundary := boundary
  interior w hw := (chambers w hw).elim fun _ H => H.2.interior H.1
  smoothU w hw := (chambers w hw).elim fun _ H => H.2.smoothU H.1
  smoothZ w hw := (chambers w hw).elim fun _ H => H.2.smoothZ H.1
  control := control
  holP := holP
  noBoundary := noBoundary
  simple := simple

end MetricFamily
end Levi.ConePencil
