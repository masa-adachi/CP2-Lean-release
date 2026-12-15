import Levi.PencilDivisor
import Levi.PencilSlices
import Levi.PencilTransition

/-!
# Gluing the energy identity in bounded charts

The frame on a whole bounded cut domain need not be the pencil frame.
The latter can even be singular at the center. The change of frame in
(10) contributes a holomorphic term along each simple moving root. We
compare the resulting sum with the intrinsic sum over the affine divisor.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology

theorem eventually_injective_at {ι : Type*} [Finite ι]
    {a : ℂ → ι → ℂ} {z : ℂ} (ha : ∀ i, ContinuousAt (fun t => a t i) z)
    (hi : Function.Injective (a z)) : ∀ᶠ t in 𝓝 z, Function.Injective (a t) := by
  have h : ∀ᶠ t in 𝓝 z, ∀ i j, a t i = a t j → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hn := ((ha i).sub (ha j)).eventually_ne
      (sub_ne_zero.mpr (fun h => hij (hi h)))
    exact hn.mono fun t ht he => False.elim (ht (sub_eq_zero.mpr he))
  exact h.mono fun _ ht _ _ => ht _ _

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ} {z : ℂ}

/-- Each cut domain has its own chart W and local frame g. It suffices
to know the distinctness and number of the contacts at z. -/
structure RegularCut (F : Form d) (U : ℂ × ℂ → ℝ) (z : ℂ) where
  count : ℕ
  piece : Fin count → MetricFamily.BoundedComponent z
  W : Fin count → ℂ × ℂ → ℂ
  g : Fin count → ℂ × ℂ → ℂ
  charts : ∀ i j, ∀ᶠ t in 𝓝 z,
    ChartTransition (piece i).family (affineFamily F U)
      (t,(piece i).s j t) id (W i) (g i)
  degree : (∑ i, (piece i).n) = d
  distinct : Function.Injective (fun a : Σ i, Fin (piece i).n =>
    W a.1 (z,(piece a.1).s a.2 z))

namespace RegularCut

variable (D : RegularCut F U z)

abbrev Labels := Σ i, Fin (D.piece i).n
def location (t : ℂ) (a : D.Labels) := D.W a.1 (t,(D.piece a.1).s a.2 t)
def localSum (t : ℂ) := ∑ i, ∑ j, ((D.piece i).family.root ((D.piece i).s j)).B t
def correction (t : ℂ) := ∑ i, ∑ j,
  frameCorrection (D.piece i).family (D.g i) (t,(D.piece i).s j t)

def localFiber : RegularFiber D.localSum z where
  count := D.count
  pieces i := (D.piece i).toComponent
  assemble := EventuallyEq.rfl

theorem holomorphic : AnalyticAt ℂ D.correction z := by
  unfold correction
  apply Finset.analyticAt_sum
  intro i _
  apply Finset.analyticAt_sum
  intro j _
  have h := (D.charts i j).self_of_nhds
  have he := (D.piece i).interior _ ((D.piece i).inside j)
  exact frameCorrection_analytic ((D.piece i).hol j) he.holP he.holQ h.unit h.unit_ne h.simple

theorem separate : ∀ᶠ t in 𝓝 z, Function.Injective (D.location t) := by
  refine eventually_injective_at ?_ D.distinct
  intro a
  have h := (D.charts a.1 a.2).self_of_nhds
  exact h.fiber.continuousAt.comp (f := fun t => (t,(D.piece a.1).s a.2 t))
    (continuousAt_id.prodMk ((D.piece a.1).hol a.2).continuousAt)

theorem compare (hF : AtCenter F) :
    baseSum (affineFamily F U) =ᶠ[𝓝 z] fun t => D.localSum t - D.correction t := by
  have hc : Fintype.card D.Labels = d := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,D.degree]
  have ha : ∀ᶠ t in 𝓝 z, ∀ i j, ChartTransition (D.piece i).family
      (affineFamily F U) (t,(D.piece i).s j t) id (D.W i) (D.g i) :=
    eventually_all.mpr fun i => eventually_all.mpr (D.charts i)
  filter_upwards [ha,D.separate] with t ht hi
  rw [hF.sum_eq U t (D.location t) hc hi (fun a => (ht a.1 a.2).target_root),
    Fintype.sum_sigma,localSum,correction,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := (ht i j).moving_corrected (s := (D.piece i).s j)
    (t := fun _ => D.W i (t,(D.piece i).s j t)) rfl rfl
  simp only [deriv_id,id_eq,one_mul] at he
  unfold contribution location
  rw [he,add_sub_cancel_right]

theorem variation (hF : AtCenter F) :
    dbar (baseSum (affineFamily F U)) z =
      ↑(4 / Real.pi * ∑ i, (D.piece i).toComponent.toCutDomain.energy) := by
  rw [dbar_congr (D.compare hF),
    dbar_sub (D.localFiber.chamber.positive.1.differentiableAt le_rfl)
      (D.holomorphic.differentiableAt.restrictScalars ℝ),
    dbar_hol D.holomorphic.differentiableAt, sub_zero]
  exact D.localFiber.equation_9

include D in
theorem positive (hF : AtCenter F) : PositiveAt (baseSum (affineFamily F U)) z := by
  have hv := D.variation hF
  exact ⟨(positive_of_holomorphic_difference D.localFiber.chamber.positive
    D.holomorphic (D.compare hF)).1, by
    rw [hv,Complex.ofReal_re]
    exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
      (Finset.sum_nonneg fun i _ => (D.piece i).toComponent.toCutDomain.energy_nonneg)⟩

end RegularCut
end Levi.ConePencil
