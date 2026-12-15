import Levi.PencilFlux
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The sign at the exceptional direction

Use the affine coordinate in which the exceptional direction is at infinity.
Under inversion the coefficient of a simple pole changes sign. A strictly
negative real limit of z B(z) implies that the field (Re B, −Im B) points
inwards on all four sides of every sufficiently large square. This proves
the strict sign needed in §10 without a circular cutoff.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set

/-- Change chart for a one-form with residue a at the origin. -/
theorem inverse_chart_limit {B A : ℂ → ℂ} {a : ℂ}
    (hA : Tendsto (fun z => z * A z) (𝓝[≠] 0) (𝓝 a))
    (hB : ∀ᶠ z in cocompact ℂ, B z = -A z⁻¹ / z ^ 2) :
    Tendsto (fun z => z * B z) (cocompact ℂ) (𝓝 (-a)) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  refine Tendsto.congr' ?_ (hA.comp hi).neg
  filter_upwards [hB, (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact]
    with z he hz
  change z ≠ 0 at hz
  change -(z⁻¹ * A z⁻¹) = z * B z
  rw [he]
  field_simp
  ring

private theorem inward {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R)
    {w : ℂ} (hw : w.re + |w.im| < 0) : R * w.re + t * w.im < 0 := by
  have h : t * w.im ≤ R * |w.im| := (le_abs_self (t * w.im)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  linarith only [h, mul_neg_of_pos_of_neg hR hw]

private theorem compare_sides {R : ℝ} (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ t : ℝ, |t| ≤ R → f t < g t) :
    (∫ t in -R..R, f t) < ∫ t in -R..R, g t :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith) hf.continuousOn hg.continuousOn
    (fun t ht => (hs t (abs_le.mpr ⟨ht.1.le,ht.2⟩)).le)
    ⟨0, ⟨neg_nonpos.mpr hR.le, hR.le⟩, hs 0 (by simpa using hR.le)⟩

/-- Strictly negative flux using only the leading Laurent coefficient. -/
theorem flux_negative {B : ℂ → ℂ} (hc : Continuous B) {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto (fun z => z * B z) (cocompact ℂ) (𝓝 (-(a : ℂ)))) :
    ∃ R : ℝ, 0 < R ∧ flux B (-R) (-R) (2*R) < 0 := by
  have hw : ∀ᶠ z in cocompact ℂ, (z * B z).re + |(z * B z).im| < 0 := by
    have h : Continuous (fun w : ℂ => w.re + |w.im|) :=
      Complex.continuous_re.add Complex.continuous_im.abs
    exact ((h.tendsto _).comp hlim).eventually (gt_mem_nhds (by simpa using ha))
  rw [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at hw
  obtain ⟨r, -, hr⟩ := hw
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have sign (z : ℂ) (hz : R ≤ ‖z‖) : (z * B z).re + |(z * B z).im| < 0 :=
    hr ((le_max_left _ _).trans hz)
  have vert (x : ℝ) : Continuous (fun t : ℝ => (B ⟨x,t⟩).re) :=
    Complex.continuous_re.comp (hc.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)))
  have horiz (y : ℝ) : Continuous (fun t : ℝ => (B ⟨t,y⟩).im) :=
    Complex.continuous_im.comp (hc.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)))
  have vv := compare_sides hR (vert R) (vert (-R)) (by
    intro t ht
    have right := inward hR ht (sign ⟨R,t⟩ ((le_abs_self R).trans (Complex.abs_re_le_norm ⟨R,t⟩)))
    have left := inward hR (show |-t| ≤ R by rwa [abs_neg])
      (sign ⟨-R,t⟩ (by simpa [abs_of_pos hR] using Complex.abs_re_le_norm ⟨-R,t⟩))
    simp only [Complex.mul_re, Complex.mul_im] at right left
    by_contra! h
    linarith only [right, left,
      mul_le_mul_of_nonneg_left h (add_nonneg (sq_nonneg R) (sq_nonneg t))])
  have hh := compare_sides hR (horiz (-R)) (horiz R) (by
    intro t ht
    have top := inward hR (show |-t| ≤ R by rwa [abs_neg])
      (sign ⟨t,R⟩ ((le_abs_self R).trans (Complex.abs_im_le_norm ⟨t,R⟩)))
    have bot := inward hR ht
      (sign ⟨t,-R⟩ (by simpa [abs_of_pos hR] using Complex.abs_im_le_norm ⟨t,-R⟩))
    simp only [Complex.mul_re, Complex.mul_im] at top bot
    by_contra! h
    linarith only [top, bot,
      mul_le_mul_of_nonneg_left h (add_nonneg (sq_nonneg R) (sq_nonneg t))])
  refine ⟨R, hR, ?_⟩
  rw [flux, show -R + 2 * R = R by ring]
  exact sub_neg.mpr ((sub_neg.mpr vv).trans (sub_pos.mpr hh))

end Levi.ConePencil
