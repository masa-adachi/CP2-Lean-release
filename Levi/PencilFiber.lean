import Levi.PencilEnergy
import Levi.PencilLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# From a family of regularized log densities to the variation formula

On an open planar component the data are P, Q, U, the simple root
branches and the regularity needed for differentiating the cone equation.
Both derivatives of the varying metric are taken from the same real
function U. Extend the two fields by zero off that component. This lets
us use bounded coordinates independently on different components.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

/-- A neighborhood of a regular fiber in local coordinates. All conditions
on these functions are local. -/
structure MetricFamily where
  P : ℂ × ℂ → ℂ
  Q : ℂ × ℂ → ℂ
  U : ℂ × ℂ → ℝ

namespace MetricFamily
variable (F : MetricFamily) (z : ℂ)

def root (s : ℂ → ℂ) : MovingRoot := ⟨F.P, F.Q, F.U, s⟩
def p (w : ℂ) := F.P (z,w)
def q (w : ℂ) := F.Q (z,w)
def u (w : ℂ) : ℂ := F.U (z,w)
def curl (w : ℂ) := (F.root id).S (z,w)
def ρ (w : ℂ) := ‖F.p z w‖ * Real.exp (F.U (z,w))
def r := variation (F.p z) (F.q z) (F.curl z) (fiberU F.U z) (baseU F.U z)
def rb := regularBar (F.p z) (F.q z) (F.u z) (baseU F.U z)

/-- The cone equation, its first variation and the interchange of mixed
derivatives. The base regularity is expressed only for the derivatives
used. These conditions are imposed also at multiple zeros. -/
structure Equation (w : ℂ) : Prop where
  holP : AnalyticAt ℂ F.P (z,w)
  holQ : AnalyticAt ℂ F.Q (z,w)
  smoothU : DifferentiableAt ℝ F.U (z,w)
  smoothW : ContDiffAt ℝ 1 (fun x : ℂ × ℂ => fiberU F.U x.1 x.2) (z,w)
  smoothZ : DifferentiableAt ℝ (baseU F.U z) w
  smoothBar : DifferentiableAt ℝ (dbar (baseU F.U z)) w
  cone : dbar (fiberU F.U z) w = ↑(‖F.p z w‖ ^ 2 * Real.exp (2 * F.U (z,w)))
  mixed : dbar (baseU F.U z) w = conj (dbar (fun t => fiberU F.U t w) z)
  source : dz (dbar (baseU F.U z)) w =
    (deriv (fun t => F.P (t,w)) z + 2 * F.p z w * baseU F.U z w) *
      conj (F.p z w) * exp (2 * F.u z w)

variable {F z} {w : ℂ}

/-- The joint first derivatives and vertical jets used in §3, together
with the real curvature equation in nearby fibers. No derivative of the
equation in the parameter is assumed. -/
structure Interior (F : MetricFamily) (z w : ℂ) : Prop where
  holP : AnalyticAt ℂ F.P (z,w)
  holQ : AnalyticAt ℂ F.Q (z,w)
  metric : MixedRegular (fun x => (F.U x : ℂ)) z w
  gradient : MixedRegular (fun x => fiberU F.U x.1 x.2) z w
  curvature : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 2 (fun v => F.U (t,v)) w ∧
    Levi.Transverse.planarLap (fun v => F.U (t,v)) w =
      4 * ‖F.P (t,w)‖ ^ 2 * Real.exp (2 * F.U (t,w))

theorem Interior.equation (h : F.Interior z w) : F.Equation z w := by
  have hp : DifferentiableAt ℂ (fun t => F.P (t,w)) z :=
    h.holP.differentiableAt.comp z (differentiableAt_id.prodMk (differentiableAt_const w))
  have hu : DifferentiableAt ℝ F.U (z,w) :=
    reCLM.differentiableAt.comp (z,w) (h.metric.smooth.differentiableAt le_rfl)
  have he := h.curvature.mono fun _ ht => equation_3 ht.1 ht.2
  obtain ⟨hb,hb'⟩ := source_U_one h.metric h.gradient hp he
  exact ⟨h.holP,h.holQ,hu,h.gradient.smooth,baseU_diff_one h.metric,hb,
    he.self_of_nhds,mixed_U_one h.metric,hb'⟩

private theorem source_eq (F : MetricFamily) (z w : ℂ) :
    F.p z w * conj (F.p z w) * exp (2 * F.u z w) =
      ↑(‖F.p z w‖ ^ 2 * Real.exp (2 * F.U (z,w))) := by
  exact (source_ofReal _ _).symm

theorem density_sq (F : MetricFamily) (z w : ℂ) :
    (F.ρ z w : ℂ)^2 = F.p z w * conj (F.p z w) * exp (2 * F.u z w) := by
  rw [source_eq, ← ofReal_pow, ρ, mul_pow, two_mul, Real.exp_add, pow_two (Real.exp _)]

namespace Equation

/-- A convenient sufficient condition when two joint derivatives are
available. The component formulation also accepts the separate first
parameter derivatives of §3. -/
theorem of_C2 (hp : AnalyticAt ℂ F.P (z,w)) (hq : AnalyticAt ℂ F.Q (z,w))
    (hu : ContDiffAt ℝ 2 F.U (z,w))
    (hw : ContDiffAt ℝ 2 (fun x : ℂ × ℂ => fiberU F.U x.1 x.2) (z,w))
    (he : ∀ᶠ t in 𝓝 z, dbar (fiberU F.U t) w =
      ↑(‖F.P (t,w)‖ ^ 2 * Real.exp (2 * F.U (t,w)) : ℝ)) :
    F.Equation z w := by
  have hd : DifferentiableAt ℂ (fun t => F.P (t,w)) z :=
    hp.differentiableAt.comp z (differentiableAt_id.prodMk (differentiableAt_const w))
  obtain ⟨hb,hb'⟩ := source_U hu hw hd he
  exact ⟨hp,hq,hu.differentiableAt (by norm_num),hw.of_le (by norm_num),baseU_diff hu,
    hb,he.self_of_nhds,mixed_U hu,hb'⟩

private theorem pw (h : F.Equation z w) : AnalyticAt ℂ (F.p z) w :=
  h.holP.comp (analyticAt_const.prod analyticAt_id)
private theorem qw (h : F.Equation z w) : AnalyticAt ℂ (F.q z) w :=
  h.holQ.comp (analyticAt_const.prod analyticAt_id)
private theorem uw (h : F.Equation z w) : DifferentiableAt ℝ (F.u z) w :=
  ofRealCLM.differentiableAt.comp w
    (h.smoothU.comp w ((differentiableAt_const z).prodMk differentiableAt_id))
private theorem ww (h : F.Equation z w) : DifferentiableAt ℝ (fiberU F.U z) w :=
  (h.smoothW.differentiableAt le_rfl).comp w ((differentiableAt_const z).prodMk differentiableAt_id)

private theorem deriv_axis {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f (z,w)) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => deriv (fun t => f (t,x.2)) x.1) (z,w) ∧
    AnalyticAt ℂ (fun x : ℂ × ℂ => deriv (fun t => f (x.1,t)) x.2) (z,w) := by
  have H (v : ℂ × ℂ) := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv
  constructor
  · apply (H (1,0)).congr
    filter_upwards [hf.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv.symm
  · apply (H (0,1)).congr
    filter_upwards [hf.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv.symm

private theorem curl_analytic (h : F.Equation z w) (s : ℂ → ℂ) :
    AnalyticAt ℂ (F.root s).S (z,w) :=
  (deriv_axis h.holP).1.sub (deriv_axis h.holQ).2

private theorem sw (h : F.Equation z w) : DifferentiableAt ℂ (F.curl z) w :=
  ((h.curl_analytic id).comp (analyticAt_const.prod analyticAt_id)).differentiableAt

/-- Both equations in (6) on the complement of the divisor. -/
theorem equation_6 (h : F.Equation z w) (hn : F.p z w ≠ 0) :
    DifferentiableAt ℝ (F.r z) w ∧ DifferentiableAt ℝ (F.rb z) w ∧
    dbar (F.r z) w = F.rb z w ∧ dz (F.rb z) w = 2 * (F.ρ z w : ℂ)^2 * F.r z w := by
  obtain ⟨hd,he⟩ := variation_dbar (U := F.u z) h.pw.differentiableAt h.qw.differentiableAt
    h.sw h.ww h.smoothZ hn (h.cone.trans (source_eq F z w).symm)
  have hs : F.curl z w + deriv (F.q z) w = deriv (fun t => F.P (t,w)) z :=
    sub_add_cancel _ _
  obtain ⟨hb,hb'⟩ := variation_eq (W := fiberU F.U z) (S := F.curl z)
    h.pw.differentiableAt h.qw.differentiableAt h.uw h.smoothBar hn rfl (by rw [hs,h.source])
  rw [density_sq]
  exact ⟨hd,hb,he,hb'⟩

variable {s : ℂ → ℂ}

theorem simple (h : F.Equation z (s z)) (hs : AnalyticAt ℂ s z)
    (ha : F.p z (s z) = 0) (hd : deriv (F.p z) (s z) ≠ 0) :
    (F.root s).Regular z := by
  exact ⟨hs.differentiableAt,ha,hd,h.holQ.differentiableAt,
    (h.curl_analytic s).differentiableAt,(deriv_axis h.holP).2.differentiableAt,
    h.smoothW.differentiableAt le_rfl,h.cone⟩

theorem smooth_coeff (h : F.Equation z (s z)) (hs : AnalyticAt ℂ s z)
    (hd : deriv (F.p z) (s z) ≠ 0) : ContDiffAt ℝ 1 (F.root s).B z := by
  have hg : AnalyticAt ℂ (F.root s).graph z := analyticAt_id.prod hs
  have hq : ContDiffAt ℝ 1 ((F.root s).Q ∘ (F.root s).graph) z :=
    (h.holQ.comp (f := (F.root s).graph) hg).contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℝ 1 ((F.root s).S ∘ (F.root s).graph) z :=
    ((h.curl_analytic s).comp (f := (F.root s).graph) hg).contDiffAt.restrict_scalars ℝ
  have hdv : ContDiffAt ℝ 1 ((F.root s).Pw ∘ (F.root s).graph) z :=
    ((deriv_axis h.holP).2.comp (f := (F.root s).graph) hg).contDiffAt.restrict_scalars ℝ
  have hw : ContDiffAt ℝ 1 ((F.root s).W ∘ (F.root s).graph) z :=
    h.smoothW.comp (f := (F.root s).graph) z (hg.contDiffAt.restrict_scalars ℝ)
  unfold MovingRoot.B
  simp only [div_eq_mul_inv]
  exact (((contDiffAt_const.mul hq).mul (hw.pow 2)).sub
    ((contDiffAt_const.mul hc).mul hw)).mul (hdv.inv hd)

end Equation

/-- The local flux after subtracting the pole terms. The domains and
branches are in the same fiber chart. -/
def corrected (F : MetricFamily) (z : ℂ) (D : Set ℂ) {n : ℕ}
    (s : Fin n → ℂ → ℂ) : ℂ → ℂ :=
  correctedFlux (fun w => D.indicator (F.r z) w * conj (D.indicator (F.rb z) w))
    (fun j => s j z) (fun j => (F.root (s j)).d z * conj ((F.root (s j)).c z))

/-- Analytic and boundary inputs on one component. The bounds concern
ordinary derivatives of the regularized product. -/
structure Component (z : ℂ) where
  family : MetricFamily
  D : Set ℂ
  openD : IsOpen D
  nullBoundary : volume (frontier D) = 0
  interior : ∀ w ∈ D, family.Interior z w
  n : ℕ
  s : Fin n → ℂ → ℂ
  hol : ∀ j, AnalyticAt ℂ (s j) z
  inside : ∀ j, s j z ∈ D
  roots : ∀ j, ∀ᶠ t in 𝓝 z, family.p t (s j t) = 0
  simple : ∀ j, deriv (family.p z) (s j z) ≠ 0
  exhaustive : ∀ w ∈ D, family.p z w = 0 → ∃ j, s j z = w
  distinct : Function.Injective (fun j => s j z)
  bounds : SliceBounds (family.corrected z D s) (fun j => s j z)

namespace Component

variable (V : Component z)

theorem eqn (w : ℂ) (hw : w ∈ V.D) : V.family.Equation z w :=
  (V.interior w hw).equation

private theorem pde :
    ∀ᵐ w : ℂ, DifferentiableAt ℝ (V.D.indicator (V.family.r z)) w ∧
      DifferentiableAt ℝ (V.D.indicator (V.family.rb z)) w ∧
      dbar (V.D.indicator (V.family.r z)) w = V.D.indicator (V.family.rb z) w ∧
      dz (V.D.indicator (V.family.rb z)) w =
        2 * ((V.D.indicator (V.family.ρ z) w : ℝ) : ℂ)^2 * V.D.indicator (V.family.r z) w := by
  have hn : ∀ᵐ w : ℂ, w ∉ frontier V.D := by
    rw [ae_iff]
    simpa using V.nullBoundary
  filter_upwards [hn,(finite_range (fun j => V.s j z)).countable.ae_not_mem volume] with w hw ha
  by_cases hd : w ∈ V.D
  · have he (f : ℂ → ℂ) : V.D.indicator f =ᶠ[𝓝 w] f := by
      filter_upwards [V.openD.mem_nhds hd] with y hy using indicator_of_mem hy _
    have hp : V.family.p z w ≠ 0 := fun h => ha (V.exhaustive w hd h)
    rw [(he _).differentiableAt_iff, (he _).differentiableAt_iff, dbar_congr (he _),
      dz_congr (he _),indicator_of_mem hd,indicator_of_mem hd,indicator_of_mem hd]
    exact (V.eqn w hd).equation_6 hp
  · have hc : w ∉ closure V.D := fun h => hw ⟨h,fun hi => hd (interior_subset hi)⟩
    have he (f : ℂ → ℂ) : V.D.indicator f =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_not_mem (fun h => hy (subset_closure h)) _
    rw [(he _).differentiableAt_iff, (he _).differentiableAt_iff, dbar_congr (he _),
      dz_congr (he _),indicator_of_not_mem hd,indicator_of_not_mem hd,indicator_of_not_mem hd]
    exact ⟨differentiableAt_const _,differentiableAt_const _,by simp [dbar],by simp [dz]⟩

/-- Construct Green data with the poles of (4) and the regular part of (6),
including the zero extension at the outer boundary. -/
def greenData : PuncturedGreen (fun j => (V.family.root (V.s j)).d z)
    (fun j => (V.family.root (V.s j)).c z) where
  center j := V.s j z
  r := V.D.indicator (V.family.r z)
  rbar := V.D.indicator (V.family.rb z)
  ρ := V.D.indicator (V.family.ρ z)
  pde := V.pde
  regular := SliceRegular.of_bounds V.bounds
  pole j := by
    have h := V.eqn _ (V.inside j)
    refine (variation_pole h.pw.differentiableAt (V.roots j).self_of_nhds (V.simple j)
      h.qw.continuousAt h.sw.continuousAt h.ww.continuousAt h.smoothZ.continuousAt).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (V.openD.mem_nhds (V.inside j))] with w hw
    rw [indicator_of_mem hw]
    rfl
  value j := by
    have h := V.eqn _ (V.inside j)
    have ht := regularBar_value (V.roots j).self_of_nhds h.pw.continuousAt
      h.qw.continuousAt h.uw.continuousAt h.smoothBar.continuousAt
    rw [h.mixed] at ht
    refine ht.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (V.openD.mem_nhds (V.inside j))] with w hw
    rw [indicator_of_mem hw]
    rfl

/-- Export a component to the calculation of (9). -/
def toCutDomain : CutDomain z where
  count := V.n
  roots j := V.family.root (V.s j)
  simple j := (V.eqn _ (V.inside j)).simple (V.hol j) (V.roots j).self_of_nhds (V.simple j)
  smooth j := (V.eqn _ (V.inside j)).smooth_coeff (V.hol j) (V.simple j)
  field := V.greenData
  centers _ := rfl

end Component
end MetricFamily
end Levi.ConePencil
