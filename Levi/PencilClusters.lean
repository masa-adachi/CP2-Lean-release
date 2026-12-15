import Levi.PencilFiber
import Mathlib.Analysis.Calculus.Deriv.Prod
import Levi.PencilSurvival
import Levi.PencilLaplacian
import Levi.PencilTrace
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Interior clusters at a change of topology

The trace formula (11) uses a fixed disk in a surviving component.
Interior compactness and uniqueness give a common limit for the reduced
log density and its gradient at moving points. We pass directly to the
circle and disk integrals along the filter of regular parameters. In
particular the approximating metrics need not extend across the critical
set, and the limiting roots need no labeling or separation.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric MeasureTheory Complex Levi.Transverse
open scoped ContDiff Real ComplexConjugate

section Integrals
variable {ι : Type*} {l : Filter ι} {Y : Type*} [MetricSpace Y] {K : Set Y}

/-- On a compact set, joint convergence at each point gives a single
eventual bound, including for parameters in a non-open set. -/
private theorem compact_bound (hk : IsCompact K) {F : ι → Y → ℂ} {f : Y → ℂ}
    (hlim : ∀ y ∈ K, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    ∃ M : ℝ, ∀ᶠ t in l, ∀ y ∈ K, ‖F t y‖ ≤ M := by
  refine hk.induction_on (p := fun s => ∃ M : ℝ, ∀ᶠ t in l, ∀ y ∈ s, ‖F t y‖ ≤ M)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M, hm⟩
    exact ⟨M, hm.mono fun _ h y hy => h y (hst hy)⟩
  · rintro s t ⟨M, hm⟩ ⟨N, hn⟩
    refine ⟨max M N, ?_⟩
    filter_upwards [hm,hn] with i hi hj
    rintro y (hy | hy)
    · exact (hi y hy).trans (le_max_left _ _)
    · exact (hj y hy).trans (le_max_right _ _)
  · intro y hy
    obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp
      ((hlim y hy).norm.eventually (gt_mem_nhds (lt_add_one ‖f y‖)))
    exact ⟨{x | q x},mem_nhdsWithin_of_mem_nhds hq,‖f y‖+1,
      hp.mono fun _ ht _ hx => le_of_lt (he ht hx)⟩

variable [MeasureSpace Y] [BorelSpace Y]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)] [l.IsCountablyGenerated]

private theorem integral_limit (hk : IsCompact K) {D : Set Y}
    (hd : MeasurableSet D) (hs : D ⊆ K) {F : ι → Y → ℂ} {f : Y → ℂ}
    (hc : ∀ᶠ t in l, ContinuousOn (F t) K)
    (hlim : ∀ y ∈ K, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 y) (𝓝 (f y))) :
    Tendsto (fun t => ∫ y in D, F t y) l (𝓝 (∫ y in D, f y)) := by
  obtain ⟨M,hM⟩ := compact_bound hk hlim
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact hc.mono fun _ h => (h.mono hs).aestronglyMeasurable hd
  · filter_upwards [hM] with t ht
    filter_upwards [ae_restrict_mem hd] with y hy using ht y (hs hy)
  · exact integrableOn_const.mpr (Or.inr ((measure_mono hs).trans_lt hk.measure_lt_top))
  · filter_upwards [ae_restrict_mem hd] with y hy
    exact (hlim y (hs hy)).comp (tendsto_id.prodMk (tendsto_const_nhds (x := y)))

/-- A filter version of (11). Only joint limits at the target parameter
and continuity in each individual regular fiber are required. -/
theorem tendsto_clusterTrace {r : ℝ} {c : ℂ} (hr : 0 < r)
    {H G : ι → ℂ → ℂ} {h g : ℂ → ℂ}
    (hc : ∀ᶠ t in l, ContinuousOn (H t) (sphere c r))
    (gc : ∀ᶠ t in l, ContinuousOn (G t) (closedBall c r))
    (hh : ∀ w ∈ sphere c r, Tendsto (Function.uncurry H) (l ×ˢ 𝓝 w) (𝓝 (h w)))
    (hg : ∀ w ∈ closedBall c r, Tendsto (Function.uncurry G) (l ×ˢ 𝓝 w) (𝓝 (g w))) :
    Tendsto (fun t => clusterTrace c r (H t) (G t)) l (𝓝 (clusterTrace c r h g)) := by
  have hcirc : Tendsto (fun t => ∮ w in C(c,r), H t w) l (𝓝 (∮ w in C(c,r), h w)) := by
    simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      deriv_circleMap, smul_eq_mul]
    apply integral_limit (isCompact_Icc (a := 0) (b := 2 * π))
      measurableSet_Ioc Ioc_subset_Icc_self
    · filter_upwards [hc] with t ht
      exact (((continuous_circleMap 0 r).mul continuous_const).mul
        (ht.comp_continuous (continuous_circleMap c r)
          (fun θ => circleMap_mem_sphere c hr.le θ))).continuousOn
    · intro θ _
      have h₁ := ((continuous_circleMap 0 r).tendsto θ).comp (tendsto_snd (f := l))
      have h₂ := (hh _ (circleMap_mem_sphere c hr.le θ)).comp
        (tendsto_fst.prodMk (((continuous_circleMap c r).tendsto θ).comp tendsto_snd))
      exact (h₁.mul_const I).mul h₂
  have hdisk := integral_limit (isCompact_closedBall c r) measurableSet_ball
    ball_subset_closedBall gc hg
  exact (hcirc.div_const _).sub (hdisk.div_const _)

end Integrals

/-- The derivative entering (7), directly as a function of the real jet. -/
def fiberGradient (u : ℂ → ℝ) (w : ℂ) : ℂ :=
  ((fderiv ℝ u w 1 : ℂ) - I * (fderiv ℝ u w I : ℂ)) / 2

variable {u : ℂ → ℝ} {w : ℂ}

theorem fiberGradient_eq (hu : DifferentiableAt ℝ u w) :
    fiberGradient u w = dz (fun v => (u v : ℂ)) w := by
  have he (a : ℂ) : fderiv ℝ (fun v => (u v : ℂ)) w a = (fderiv ℝ u w a : ℂ) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp w hu.hasFDerivAt).fderiv a
  rw [dz,he,he,fiberGradient]

theorem fiberGradient_diff (hu : ContDiffAt ℝ 2 u w) :
    DifferentiableAt ℝ (fiberGradient u) w := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h (a : ℂ) : DifferentiableAt ℝ (fun v => (fderiv ℝ u v a : ℂ)) w :=
    ofRealCLM.differentiableAt.comp w (hd.clm_apply (differentiableAt_const a))
  simpa only [fiberGradient, div_eq_mul_inv] using
    ((h 1).sub ((h I).const_mul I)).mul_const ((2 : ℂ)⁻¹)

theorem fiberGradient_cone {P : ℂ} (hu : ContDiffAt ℝ 2 u w)
    (he : planarLap u w = 4 * ‖P‖^2 * Real.exp (2 * u w)) :
    dbar (fiberGradient u) w = P * conj P * exp (2 * (u w : ℂ)) := by
  have h : fiberGradient u =ᶠ[𝓝 w] dz (fun v => (u v : ℂ)) :=
    (hu.eventually (by simp)).mono fun _ hv => fiberGradient_eq (hv.differentiableAt (by norm_num))
  rw [dbar_congr h,dbar_dz_real hu,he,← source_ofReal]
  push_cast
  ring

private theorem gradient_limit {ι : Type*} {l : Filter ι} {U : ι → ℂ → ℝ}
    (h : Tendsto (fun p : ι × ℂ => (U p.1 p.2, fderiv ℝ (U p.1) p.2))
      (l ×ˢ 𝓝 w) (𝓝 (u w, fderiv ℝ u w))) :
    Tendsto (fun p : ι × ℂ => fiberGradient (U p.1) p.2)
      (l ×ˢ 𝓝 w) (𝓝 (fiberGradient u w)) := by
  have hv (a : ℂ) : Tendsto (fun p : ι × ℂ => (fderiv ℝ (U p.1) p.2 a : ℂ))
      (l ×ˢ 𝓝 w) (𝓝 (fderiv ℝ u w a : ℂ)) :=
    (continuous_ofReal.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto _).comp
        ((continuous_snd.tendsto _).comp h))
  exact ((hv 1).sub ((hv I).const_mul I)).div_const 2

/-- S = P_z − Q_w in the chosen fiber coordinates. -/
def clusterCurl (P Q : ℂ → ℂ → ℂ) (t w : ℂ) :=
  deriv (fun s => P s w) t - deriv (Q t) w

/-- The integrand on the circle in (11). -/
def clusterBoundary (P Q T : ℂ → ℂ) (u : ℂ → ℝ) (w : ℂ) :=
  traceNumerator Q T (fiberGradient u) w / P w

/-- The integrand on the disk in (11). -/
def clusterArea (P Q T : ℂ → ℂ) (u : ℂ → ℝ) :=
  traceSource P Q T (fiberGradient u) (fun v => (u v : ℂ))

private theorem curl_analytic {P Q : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
    (hp : AnalyticAt ℂ (Function.uncurry P) p)
    (hq : AnalyticAt ℂ (Function.uncurry Q) p) :
    AnalyticAt ℂ (Function.uncurry (clusterCurl P Q)) p := by
  have dP := ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp hp.fderiv
  have dQ := ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp hq.fderiv
  apply (dP.sub dQ).congr
  filter_upwards [hp.eventually_analyticAt, hq.eventually_analyticAt] with v hP hQ
  have a : deriv (fun s => P s v.2) v.1 =
      fderiv ℂ (Function.uncurry P) v (1,0) :=
    (hP.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq v.1
      ((hasDerivAt_id' v.1).prodMk (hasDerivAt_const v.1 v.2)) rfl).deriv
  have b : deriv (Q v.1) v.2 = fderiv ℂ (Function.uncurry Q) v (0,1) :=
    (hQ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq v.2
      ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl).deriv
  exact congrArg₂ (· - ·) a.symm b.symm

private theorem analytic_on_disk {P : ℂ → ℂ → ℂ} {z c : ℂ} {r : ℝ}
    (hp : ∀ w ∈ closedBall c r, AnalyticAt ℂ (Function.uncurry P) (z,w)) :
    ∀ᶠ t in 𝓝 z, ∀ w ∈ closedBall c r, AnalyticAt ℂ (P t) w := by
  refine (isCompact_closedBall c r).induction_on
    (p := fun s => ∀ᶠ t in 𝓝 z, ∀ w ∈ s, AnalyticAt ℂ (P t) w) (by simp) ?_ ?_ ?_
  · intro s t hs ht
    exact ht.mono fun _ h w hw => h w (hs hw)
  · intro s t hs ht
    filter_upwards [hs,ht] with v hv hv'
    rintro w (hw | hw)
    · exact hv w hw
    · exact hv' w hw
  · intro w hw
    have h := (hp w hw).eventually_analyticAt
    rw [nhds_prod_eq] at h
    obtain ⟨a,ha,b,hb,hc⟩ := eventually_prod_iff.mp h
    refine ⟨{v | b v}, mem_nhdsWithin_of_mem_nhds hb, ?_⟩
    filter_upwards [ha] with t ht
    intro v hv
    exact (hc ht hv).comp (analyticAt_const.prod analyticAt_id)

/-- The elementary data on one regular disk. No bound on the separation
of its roots is part of the definition. -/
structure DiskRoots (c : ℂ) (r : ℝ) (P Q T : ℂ → ℂ) (u : ℂ → ℝ) (B : ℂ) where
  size : ℕ
  a : Fin size → ℂ
  roots : Function.Injective a
  inside : ∀ j, a j ∈ ball c r
  zeros : ∀ w ∈ closedBall c r, P w = 0 ↔ w ∈ Set.range a
  simple : ∀ j, deriv P (a j) ≠ 0
  smooth : ∀ w ∈ closedBall c r, ContDiffAt ℝ 2 u w
  equation : ∀ w ∈ closedBall c r, planarLap u w = 4 * ‖P w‖^2 * Real.exp (2 * u w)
  sum : B = ∑ j, traceNumerator Q T (fiberGradient u) (a j) / deriv P (a j)

namespace DiskRoots
variable {c : ℂ} {r : ℝ} {P Q T : ℂ → ℂ} {B : ℂ}
    (E : DiskRoots c r P Q T u B)

def simpleCluster
    (hp : ∀ w ∈ closedBall c r, AnalyticAt ℂ P w)
    (hq : ∀ w ∈ closedBall c r, AnalyticAt ℂ Q w)
    (ht : ∀ w ∈ closedBall c r, AnalyticAt ℂ T w) :
    SimpleCluster c r (clusterBoundary P Q T u) (clusterArea P Q T u) B where
  size := E.size
  a := E.a
  P := P
  Q := Q
  S := T
  W := fiberGradient u
  U w := ↑(u w)
  roots := E.roots
  inside := E.inside
  zeros := E.zeros
  simple := E.simple
  holP := hp
  holQ w hw := (hq w hw).differentiableAt
  holS w hw := (ht w hw).differentiableAt
  diffW w hw := fiberGradient_diff (E.smooth w hw)
  cone w hw := fiberGradient_cone (E.smooth w hw) (E.equation w hw)
  boundary _ _ := rfl
  area _ _ := rfl
  sum := E.sum

include E in
theorem continuous_integrands (hp : ∀ w ∈ closedBall c r, AnalyticAt ℂ P w)
    (hq : ∀ w ∈ closedBall c r, AnalyticAt ℂ Q w)
    (ht : ∀ w ∈ closedBall c r, AnalyticAt ℂ T w) :
    ContinuousOn (clusterBoundary P Q T u) (sphere c r) ∧
    ContinuousOn (clusterArea P Q T u) (closedBall c r) := by
  have p : ContinuousOn P (closedBall c r) := fun _ hw =>
    (hp _ hw).continuousAt.continuousWithinAt
  have q : ContinuousOn Q (closedBall c r) := fun _ hw =>
    (hq _ hw).continuousAt.continuousWithinAt
  have t : ContinuousOn T (closedBall c r) := fun _ hw =>
    (ht _ hw).continuousAt.continuousWithinAt
  have g : ContinuousOn (fiberGradient u) (closedBall c r) := fun _ hw =>
    (fiberGradient_diff (E.smooth _ hw)).continuousAt.continuousWithinAt
  have v : ContinuousOn (fun x => (u x : ℂ)) (closedBall c r) :=
    continuous_ofReal.comp_continuousOn (fun _ hw =>
      (E.smooth _ hw).continuousAt.continuousWithinAt)
  constructor
  · have hN : ContinuousOn (traceNumerator Q T (fiberGradient u)) (closedBall c r) :=
      ((continuousOn_const.mul q).mul (g.pow 2)).sub ((continuousOn_const.mul t).mul g)
    refine (hN.mono sphere_subset_closedBall).div (p.mono sphere_subset_closedBall) ?_
    intro w hw hn
    obtain ⟨j,rfl⟩ := (E.zeros w (sphere_subset_closedBall hw)).mp hn
    exact (mem_ball.mp (E.inside j)).ne (mem_sphere.mp hw)
  · exact ((((continuousOn_const.mul q).mul g).sub (continuousOn_const.mul t)).mul
      (continuous_conj.comp_continuousOn p)).mul (continuousOn_const.mul v).cexp

end DiskRoots

/-- A fixed disk strictly inside a surviving component. The two
holomorphic coefficients exist through the exceptional parameter. The
metric is only required along the regular approach filter. -/
structure SurvivingCluster (K : Set ℂ) (z : ℂ) where
  B : ℂ → ℂ
  c : ℂ
  r : ℝ
  S : Surviving (𝓝[Kᶜ] z)
  Q : ℂ → ℂ → ℂ
  radius : 0 < r
  disk : closedBall c r ⊆ S.D
  precompact : S.Precompact
  holP : ∀ w ∈ closedBall c r, AnalyticAt ℂ (Function.uncurry S.Pn) (z,w)
  holQ : ∀ w ∈ closedBall c r, AnalyticAt ℂ (Function.uncurry Q) (z,w)
  avoids : ∀ w ∈ sphere c r, S.Pn z w ≠ 0
  regular : ∀ᶠ t in 𝓝[Kᶜ] z,
    Nonempty (DiskRoots c r (S.Pn t) (Q t) (clusterCurl S.Pn Q t) (S.U t) (B t))

namespace SurvivingCluster
variable {K : Set ℂ} {z : ℂ} (D : SurvivingCluster K z)

/-- The original metric family in this disk's coordinates. -/
def family : MetricFamily :=
  ⟨Function.uncurry D.S.Pn, Function.uncurry D.Q, Function.uncurry D.S.U⟩

abbrev Roots (t : ℂ) :=
  DiskRoots D.c D.r (D.S.Pn t) (D.Q t) (clusterCurl D.S.Pn D.Q t) (D.S.U t) (D.B t)

/-- The contribution at a chosen regular root uses the same coefficient
as in the smooth variation formula. Its value does not depend on the
continuation chosen for that root away from the given fiber. -/
theorem term_moving {t : ℂ} (E : D.Roots t) (j : Fin E.size) {s : ℂ → ℂ} (hs : s t = E.a j) :
    traceNumerator (D.Q t) (clusterCurl D.S.Pn D.Q t) (fiberGradient (D.S.U t)) (E.a j) /
      deriv (D.S.Pn t) (E.a j) = (D.family.root s).B t := by
  have hg := fiberGradient_eq
    ((E.smooth (E.a j) (ball_subset_closedBall (E.inside j))).differentiableAt (by norm_num))
  unfold traceNumerator
  rw [hg]
  unfold MovingRoot.B MovingRoot.graph
  change _ = (2 * D.family.Q (t,s t) * (D.family.root s).W (t,s t) ^ 2 -
    2 * (D.family.root s).S (t,s t) * (D.family.root s).W (t,s t)) /
      (D.family.root s).Pw (t,s t)
  rw [hs]
  rfl

theorem sum_moving {t : ℂ} (E : D.Roots t) :
    D.B t = ∑ j, (D.family.root (fun _ => E.a j)).B t :=
  E.sum.trans (Finset.sum_congr rfl fun j _ => D.term_moving E j rfl)


def boundary (t : ℂ) :=
  clusterBoundary (D.S.Pn t) (D.Q t) (clusterCurl D.S.Pn D.Q t) (D.S.U t)

def area (t : ℂ) :=
  clusterArea (D.S.Pn t) (D.Q t) (clusterCurl D.S.Pn D.Q t) (D.S.U t)

private theorem holCurl (w : ℂ) (hw : w ∈ closedBall D.c D.r) :
    AnalyticAt ℂ (Function.uncurry (clusterCurl D.S.Pn D.Q)) (z,w) :=
  curl_analytic (D.holP w hw) (D.holQ w hw)

/-- Construct the inputs to (11) on each approaching disk using its
own simple zeros and the real curvature equation. -/
theorem approaching :
    ∀ᶠ t in 𝓝[Kᶜ] z,
      Nonempty (SimpleCluster D.c D.r (D.boundary t) (D.area t) (D.B t)) ∧
      ContinuousOn (D.boundary t) (sphere D.c D.r) ∧
      ContinuousOn (D.area t) (closedBall D.c D.r) := by
  filter_upwards [D.regular,
    (analytic_on_disk D.holP).filter_mono nhdsWithin_le_nhds,
    (analytic_on_disk D.holQ).filter_mono nhdsWithin_le_nhds,
    (analytic_on_disk D.holCurl).filter_mono nhdsWithin_le_nhds] with t hr hp hq hs
  obtain ⟨E⟩ := hr
  exact ⟨⟨E.simpleCluster hp hq hs⟩, E.continuous_integrands hp hq hs⟩

private theorem coeff_limits {w : ℂ} (hw : w ∈ closedBall D.c D.r) :
    Tendsto (Function.uncurry D.S.Pn) (𝓝[Kᶜ] z ×ˢ 𝓝 w) (𝓝 (D.S.Pn z w)) ∧
    Tendsto (Function.uncurry D.Q) (𝓝[Kᶜ] z ×ˢ 𝓝 w) (𝓝 (D.Q z w)) ∧
    Tendsto (Function.uncurry (clusterCurl D.S.Pn D.Q)) (𝓝[Kᶜ] z ×ˢ 𝓝 w)
      (𝓝 (clusterCurl D.S.Pn D.Q z w)) := by
  have h : 𝓝[Kᶜ] z ×ˢ 𝓝 w ≤ 𝓝 (z,w) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  exact ⟨(D.holP w hw).continuousAt.tendsto.mono_left h,
    (D.holQ w hw).continuousAt.tendsto.mono_left h,
    (D.holCurl w hw).continuousAt.tendsto.mono_left h⟩

/-- The limit uses only U and its first derivative on the limiting disk.
It is insensitive to any assignment of metric values on the critical fibers. -/
def traceAt (u : ℂ → ℝ) :=
  clusterTrace D.c D.r
    (clusterBoundary (D.S.Pn z) (D.Q z) (clusterCurl D.S.Pn D.Q z) u)
    (clusterArea (D.S.Pn z) (D.Q z) (clusterCurl D.S.Pn D.Q z) u)

/-- The regular sum converges to (11) evaluated on the unique limiting
metric. No holomorphic branch of any root on the limiting fiber is used. -/
theorem tends_to_trace {u : ℂ → ℝ}
    (hu : ∀ w ∈ D.S.D, Tendsto (fun p : ℂ × ℂ =>
      (D.S.U p.1 p.2, fderiv ℝ (D.S.U p.1) p.2))
      (𝓝[Kᶜ] z ×ˢ 𝓝 w) (𝓝 (u w, fderiv ℝ u w))) :
    Tendsto D.B (𝓝[Kᶜ] z) (𝓝 (D.traceAt u)) := by
  have ha := D.approaching
  have hb : ∀ᶠ t in 𝓝[Kᶜ] z, ContinuousOn (D.boundary t) (sphere D.c D.r) :=
    ha.mono fun _ ht => ht.2.1
  have hg : ∀ᶠ t in 𝓝[Kᶜ] z, ContinuousOn (D.area t) (closedBall D.c D.r) :=
    ha.mono fun _ ht => ht.2.2
  have he : (fun t => clusterTrace D.c D.r (D.boundary t) (D.area t)) =ᶠ[𝓝[Kᶜ] z] D.B := by
    filter_upwards [ha] with t ht
    obtain ⟨C⟩ := ht.1
    exact (C.equation_11 D.radius ht.2.2).symm
  unfold traceAt
  refine Tendsto.congr' he (tendsto_clusterTrace D.radius hb hg ?_ ?_)
  · intro w hw
    have hw' := sphere_subset_closedBall hw
    obtain ⟨hp,hq,hs⟩ := D.coeff_limits hw'
    have hW := gradient_limit (hu w (D.disk hw'))
    exact ((((hq.const_mul 2).mul (hW.pow 2)).sub ((hs.const_mul 2).mul hW))).div hp
      (D.avoids w hw)
  · intro w hw
    obtain ⟨hp,hq,hs⟩ := D.coeff_limits hw
    have hW := gradient_limit (hu w (D.disk hw))
    have hU := (continuous_ofReal.tendsto _).comp
      ((continuous_fst.tendsto _).comp (hu w (D.disk hw)))
    exact ((((hq.const_mul 4).mul hW).sub (hs.const_mul 2)).mul
      ((continuous_conj.tendsto _).comp hp)).mul (hU.const_mul 2).cexp

/-- Identify the limiting function by comparison, then pass to both
integrals. The conclusion includes the equation on the surviving component. -/
theorem limit_solution [NeBot (𝓝[Kᶜ] z)] :
    ∃ u : ℂ → ℝ, (∀ w ∈ D.S.D, ContDiffAt ℝ ∞ u w) ∧
      (∀ w ∈ D.S.D, planarLap u w = 4 * ‖D.S.P w‖^2 * Real.exp (2 * u w)) ∧
      Tendsto D.B (𝓝[Kᶜ] z) (𝓝 (D.traceAt u)) := by
  obtain ⟨u,hs,he,hu⟩ := D.precompact.converges
  exact ⟨u, hs, he, D.tends_to_trace hu⟩

theorem has_limit : ∃ b, Tendsto D.B (𝓝[Kᶜ] z) (𝓝 b) := by
  rcases (𝓝[Kᶜ] z).eq_or_neBot with h | h
  · exact ⟨0, by rw [h]; exact tendsto_bot⟩
  obtain ⟨u,_,_,hu⟩ := D.limit_solution
  exact ⟨D.traceAt u,hu⟩

end SurvivingCluster
end Levi.ConePencil
