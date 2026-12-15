import Levi.Integration
import Levi.LipschitzIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact-support Stokes in real dimension four

In coordinates a three-form is written as the contraction of the Euclidean
volume form with a vector field. Its differential has coefficient `divergence`.
The chart pieces below use the vector fields of the localized primitives,
so the derivatives of the partition functions are included. The change of
variables for each chart and the decomposition of the global density are
geometric inputs. No zero-integral hypothesis is used.
-/

noncomputable section
open MeasureTheory Filter Set Function
open scoped NNReal Topology
open Levi.Integration

namespace Levi.LocalStokes

abbrev E := Fin 4 → ℝ

def divergence (f : E → E) (x : E) : ℝ :=
  ∑ i : Fin 4, fderiv ℝ f x (Pi.single i 1) i

variable {f : E → E}

theorem divergence_continuous (h : ContDiff ℝ 1 f) : Continuous (divergence f) := by
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((h.continuous_fderiv le_rfl).clm_apply continuous_const)

theorem divergence_support (f : E → E) : support (divergence f) ⊆ tsupport f := by
  intro x hx
  apply support_fderiv_subset ℝ
  intro hz
  exact hx (by simp [divergence, hz])

/-- Place the support strictly inside a box, so all boundary integrals vanish. -/
theorem euclidean (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ExactIntegral volume (divergence f) := by
  have hi : Integrable (divergence f) volume :=
    (divergence_continuous h).integrable_of_hasCompactSupport (hc.mono' (divergence_support f))
  refine ⟨hi, ?_⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hc.isCompact.isBounded
  let R := max r 0
  let a : E := fun _ => -R
  let b : E := fun _ => R
  have hR : 0 ≤ R := le_max_right _ _
  have hab : a ≤ b := fun _ => neg_nonpos.mpr hR |>.trans hR
  have bound {x : E} (hx : x ∈ tsupport f) (i : Fin 4) : a i < x i ∧ x i < b i := by
    have lt : ‖x‖ < R :=
      (mem_ball_zero_iff.mp (hr hx)).trans_le (le_max_left _ _)
    exact abs_lt.mp (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans_lt lt)
  have hzero (x : E) (hx : x ∉ Icc a b) : divergence f x = 0 := by
    by_contra hn
    have hxs := divergence_support f hn
    exact hx ⟨fun i => (bound hxs i).1.le, fun i => (bound hxs i).2.le⟩
  have front (i : Fin 4) (x : Fin 3 → ℝ) : f (i.insertNth (b i) x) = 0 := by
    by_contra hn
    have hb := (bound (subset_tsupport f hn) i).2
    rw [Fin.insertNth_apply_same] at hb
    exact lt_irrefl _ hb
  have back (i : Fin 4) (x : Fin 3 → ℝ) : f (i.insertNth (a i) x) = 0 := by
    by_contra hn
    have ha := (bound (subset_tsupport f hn) i).1
    rw [Fin.insertNth_apply_same] at ha
    exact lt_irrefl _ ha
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (integral_divergence_of_hasFDerivWithinAt_off_countable (n := 3) a b hab f
    (fderiv ℝ f) ∅ countable_empty h.continuous.continuousOn
    (fun x _ => (h.differentiable le_rfl x).hasFDerivAt) hi.integrableOn).trans ?_
  simp [front, back]

/-- The compact-support Stokes formula allows locally Lipschitz
fields. Rademacher's theorem gives a common set on which differentiating
all components yields the derivative of the field. -/
theorem euclidean_lip (h : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ExactIntegral volume (divergence f) := by
  obtain ⟨K,hK⟩ := lipschitz_of_compact h hc
  have he (i : Fin 4) :
      ExactIntegral volume (fun x => fderiv ℝ f x (Pi.single i 1) i) := by
    let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
    obtain ⟨hi,hz⟩ := integral_lip_direction volume (p.lipschitz.locallyLipschitz.comp h)
      (hc.comp_left (map_zero p)) (Pi.single i 1)
    have eq : (fun x => fderiv ℝ (p ∘ f) x (Pi.single i 1)) =ᵐ[volume]
        (fun x => fderiv ℝ f x (Pi.single i 1) i) := by
      filter_upwards [hK.ae_differentiableAt (μ := volume)] with x hx
      rw [(p.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
      rfl
    exact ⟨hi.congr eq,(integral_congr_ae eq.symm).trans hz⟩
  have hi (i : Fin 4) (_ : i ∈ Finset.univ) := (he i).integrable
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold divergence
  rw [integral_finset_sum _ hi]
  exact Finset.sum_eq_zero fun i _ => (he i).zero

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℝ}

/-- Chart coordinates extended measurably outside the source. The factor `weight`
represents Euclidean volume relative to the chosen measure and is extended by
zero outside the chart. The vector field is extended by zero off the target. -/
structure Piece (μ : Measure Y) where
  chart : Y → E
  weight : Y → ℝ≥0
  target : Set E
  measurable : Measurable weight
  change : MeasurePreserving chart (μ.withDensity fun x => weight x) (volume.restrict target)
  field : E → E
  lip : LocallyLipschitz field
  compact : HasCompactSupport field
  inside : tsupport field ⊆ target

namespace Piece

/-- A continuously differentiable chart field is admissible in particular. -/
def of_smooth (chart : Y → E) (weight : Y → ℝ≥0) (target : Set E)
    (measurable : Measurable weight)
    (change : MeasurePreserving chart (μ.withDensity fun x => weight x) (volume.restrict target))
    (field : E → E) (smooth : ContDiff ℝ 1 field) (compact : HasCompactSupport field)
    (inside : tsupport field ⊆ target) : Piece μ :=
  ⟨chart,weight,target,measurable,change,field,smooth.locallyLipschitz,compact,inside⟩

variable (P : Piece μ)

def density (y : Y) : ℝ := P.weight y • divergence P.field (P.chart y)

theorem exactIntegral : ExactIntegral μ P.density := by
  have eu := euclidean_lip P.lip P.compact
  have ir : Integrable (divergence P.field) (volume.restrict P.target) :=
    eu.integrable.restrict
  have im := (P.change.integrable_comp ir.aestronglyMeasurable).mpr ir
  refine ⟨(integrable_withDensity_iff_integrable_smul P.measurable).mp im, ?_⟩
  unfold density
  rw [← integral_withDensity_eq_integral_smul P.measurable
    (fun y => divergence P.field (P.chart y))]
  rw [← integral_map P.change.measurable.aemeasurable
    (f := divergence P.field) (by rw [P.change.map_eq]; exact ir.aestronglyMeasurable),
    P.change.map_eq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans eu.zero
  intro x hx
  by_contra hn
  exact hx (P.inside (divergence_support P.field hn))

end Piece

/-- The identity of densities is local and almost everywhere. In applications
it is obtained by differentiating a finite partition of the primitive. -/
structure Decomposition (μ : Measure Y) (g : Y → ℝ) where
  count : ℕ
  piece : Fin count → Piece μ
  eq : g =ᵐ[μ] fun y => ∑ i, (piece i).density y

theorem Decomposition.exactIntegral (A : Decomposition μ g) : ExactIntegral μ g := by
  have hi (i : Fin A.count) (_ : i ∈ Finset.univ) := (A.piece i).exactIntegral.integrable
  refine ⟨(integrable_finset_sum _ hi).congr A.eq.symm, ?_⟩
  rw [integral_congr_ae A.eq, integral_finset_sum _ hi]
  exact Finset.sum_eq_zero fun i _ => (A.piece i).exactIntegral.zero


/-- Contract a covector with a vector by expanding the vector in coordinates. -/
private theorem contraction (L : E →L[ℝ] ℝ) (v : E) :
    ∑ i : Fin 4, L (Pi.single i 1) * v i = L v := by
  have he : ∑ i : Fin 4, v i • (Pi.single i 1 : E) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ i : Fin 4, v i • (Pi.single i 1 : E)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [he]

theorem divergence_product {a : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    divergence (fun y => a y • f y) x =
      a x * divergence f x + fderiv ℝ a x (f x) := by
  unfold divergence
  rw [(ha.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, contraction]

/-- Compatibility at one point of a localized primitive with the original
three-form, the coefficient `g` of its differential, and the partition function
`u`. A common curve represents the vector dual to the original three-form
relative to the global volume. In an active chart its velocity is the local
vector multiplied by the change-of-volume factor. -/
def Piece.Localizes (P : Piece μ) (g u : Y → ℝ) (x : Y) (γ : ℝ → Y) : Prop :=
  ((u ∘ γ =ᶠ[𝓝 0] fun _ => 0) ∧
    (P.weight x = 0 ∨ P.chart x ∉ tsupport P.field)) ∨
  ∃ (a : E → ℝ) (v : E → E),
    DifferentiableAt ℝ a (P.chart x) ∧ DifferentiableAt ℝ v (P.chart x) ∧
    P.field =ᶠ[𝓝 (P.chart x)] (fun y => a y • v y) ∧
    u ∘ γ =ᶠ[𝓝 0] a ∘ (P.chart ∘ γ) ∧
    HasDerivAt (P.chart ∘ γ) ((P.weight x : ℝ) • v (P.chart x)) 0 ∧
    g x = P.weight x • divergence v (P.chart x)

theorem Piece.Localizes.derivative {P : Piece μ} {u : Y → ℝ} {x : Y} {γ : ℝ → Y}
    (h : P.Localizes g u x γ) (hx : γ 0 = x) :
    HasDerivAt (u ∘ γ) (P.density x - u x * g x) 0 := by
  rcases h with ⟨hu, hzero⟩ | ⟨a,v,ha,hv,heq,hu,hγ,hg⟩
  · have hz : P.density x = 0 := by
      unfold Piece.density
      rcases hzero with hw | hs
      · rw [hw, zero_smul]
      · have hd : divergence P.field (P.chart x) = 0 := by
          by_contra hn
          exact hs (divergence_support P.field hn)
        rw [hd, smul_zero]
    have hux : u x = 0 := by simpa [hx] using hu.self_of_nhds
    rw [hz, hux, zero_mul, sub_zero]
    exact (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hu
  · have hux : u x = a (P.chart x) := by simpa [hx] using hu.self_of_nhds
    have hchain := (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
      (by simp [hx])).congr_of_eventuallyEq hu
    have hd : divergence P.field (P.chart x) =
        a (P.chart x) * divergence v (P.chart x) +
          fderiv ℝ a (P.chart x) (v (P.chart x)) := by
      rw [← divergence_product ha hv]
      unfold divergence
      rw [heq.fderiv_eq]
    rw [Piece.density, hd, hg, hux, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      mul_add, mul_left_comm (P.weight x : ℝ) (a (P.chart x)), add_sub_cancel_left]
    rwa [map_smul, smul_eq_mul] at hchain

/-- A finite partition of the primitive. Only constancy of the sum along the
chosen curves is needed, allowing the curves to be constant off the support.
Where `g` is nonzero the partition must sum to one. -/
structure Partition (μ : Measure Y) (g : Y → ℝ) where
  count : ℕ
  piece : Fin count → Piece μ
  u : Fin count → Y → ℝ
  localize : ∀ᵐ x ∂μ, ∃ γ : ℝ → Y, γ 0 = x ∧
    (∀ i, (piece i).Localizes g (u i) x γ) ∧
    (∀ᶠ t in 𝓝 0, ∑ i, u i (γ t) = ∑ i, u i x) ∧
    (g x ≠ 0 → ∑ i, u i x = 1)

/-- Derivatives of partition functions cancel by differentiation along a
single curve in each tangent direction used in the contraction. -/
def Partition.decomposition (A : Partition μ g) : Decomposition μ g where
  count := A.count
  piece := A.piece
  eq := by
    filter_upwards [A.localize] with x hx
    obtain ⟨γ,hx,hcomp,hconst,hunit⟩ := hx
    have hder := HasDerivAt.sum (u := Finset.univ) (A := fun i => A.u i ∘ γ)
      (A' := fun i => (A.piece i).density x - A.u i x * g x)
      (fun i _ => (hcomp i).derivative hx)
    have he := hder.unique ((hasDerivAt_const _ (∑ i, A.u i x)).congr_of_eventuallyEq hconst)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at he
    change g x = ∑ i, (A.piece i).density x
    rw [he]
    by_cases hz : g x = 0
    · rw [hz, mul_zero]
    · rw [hunit hz, one_mul]

theorem Partition.exactIntegral (A : Partition μ g) : ExactIntegral μ g :=
  A.decomposition.exactIntegral

end Levi.LocalStokes
