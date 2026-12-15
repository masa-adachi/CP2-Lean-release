import Levi.Plane
import Levi.DiskCurvature
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparison for cone metrics on a bounded planar domain

For the reduced density H in §2 the equation ΔH = 4 |P|² exp(2H) has
smooth coefficients even at a multiple zero of P. The comparison argument
uses a strictly subharmonic perturbation on a positive superlevel set. It
only needs a boundary estimate on the difference of two solutions, so the
individual logarithms can diverge. No regularity of the boundary is assumed.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Levi.Transverse
open scoped ContDiff RealInnerProductSpace

variable {D : Set ℂ} {u v : ℂ → ℝ} {P : ℂ → ℂ}

/-- Restrict to the line through x in the direction w. If the second
derivative were positive, the first derivative would be positive immediately
to the right of 0. The mean value theorem rules this out. -/
private theorem along_nonpos {x : ℂ} (hu : ContDiffAt ℝ ∞ u x)
    (hm : IsLocalMax u x) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ u z w) x w ≤ 0 := by
  let c : ℝ → ℂ := fun t => x + t • w
  let g := fun z => fderiv ℝ u z w
  have h0 : c 0 = x := by simp [c]
  have hc (t : ℝ) : HasDerivAt c w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  have hcont : Tendsto c (𝓝 0) (𝓝 x) := h0 ▸ (hc 0).continuousAt.tendsto
  have hM : IsLocalMax (u ∘ c) 0 :=
    (show IsLocalMax u (c 0) by rwa [h0]).comp_continuous (hc 0).continuousAt
  have hdiff : ∀ᶠ t in 𝓝 0, HasDerivAt (u ∘ c) ((g ∘ c) t) t := by
    filter_upwards [hcont.eventually ((hu.of_le (m := 1) (by simp)).eventually (by simp))]
      with t ht
    exact (ht.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hg : DifferentiableAt ℝ g (c 0) := by
    rw [h0]
    exact ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hg' := hg.hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  rw [h0] at hg'
  by_contra! hpos
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg').mono_left (nhdsGT_le_nhdsNE _)
  have hright := eventually_nhdsWithin_iff.mp (ht.eventually (lt_mem_nhds hpos))
  have hmax : ∀ᶠ t in 𝓝 0, (u ∘ c) t ≤ (u ∘ c) 0 := hM
  obtain ⟨l,r,hz,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hdiff.and (hmax.and hright))
  obtain ⟨b,hb,hbr⟩ := exists_between hz.2
  have sub : Icc 0 b ⊆ Ioo l r := Icc_subset_Ioo hz.1 hbr
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (u ∘ c) (g ∘ c) hb
    (fun y hy => (hsub (sub hy)).1.continuousAt.continuousWithinAt)
    (fun y hy => (hsub (sub (Ioo_subset_Icc_self hy))).1)
  have hp : 0 < slope (g ∘ c) 0 t := (hsub (sub (Ioo_subset_Icc_self ht))).2.2 ht.1
  rw [slope_def_field, hM.hasDerivAt_eq_zero hdiff.self_of_nhds, sub_zero, sub_zero,
    div_pos_iff_of_pos_right ht.1, he] at hp
  exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hsub (sub (right_mem_Icc.mpr hb.le))).2.1)
    (sub_nonneg.mpr hb.le)) hp

/-- The classical pointwise maximum principle at an arbitrary point. -/
theorem planarLap_at_max {x : ℂ} (hu : ContDiffAt ℝ ∞ u x)
    (hm : IsLocalMax u x) : planarLap u x ≤ 0 :=
  add_nonpos (along_nonpos hu hm 1) (along_nonpos hu hm Complex.I)

/-- A strict quadratic barrier with the Euclidean normalization of (2). -/
theorem planarLap_quadratic (b c : ℝ) (x : ℂ) :
    planarLap (fun z => b + c * ‖z‖ ^ 2) x = 4 * c := by
  have dd (w : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ (fun z : ℂ => c * ‖z‖ ^ 2) y w) x w =
        c * (2 * ‖w‖ ^ 2) := by
    have he : (fun y => fderiv ℝ (fun z : ℂ => c * ‖z‖ ^ 2) y w) =
        (fun y : ℂ => c * (2 * ⟪y,w⟫)) := by
      ext y
      have hd := ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_mul c).fderiv
      simp only [id_eq] at hd
      rw [hd]
      simp [two_smul, two_mul]
      ring
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_const w x)
    simp only [id_eq] at hi
    rw [he, ((hi.const_mul 2).const_mul c).fderiv]
    simp [fderivInnerCLM_apply, real_inner_self_eq_norm_sq]
  rw [planarLap_const_add, planarLap, dd, dd, norm_one, Complex.norm_I]
  ring

/-- The maximum principle needs subharmonicity only where the function
is positive. The superlevel condition allows boundary values of −∞. -/
theorem planar_maximum (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z)
    (hΔ : ∀ z ∈ D, 0 < u z → 0 ≤ planarLap u z)
    (htr : ∀ δ : ℝ, 0 < δ → IsCompact {z | z ∈ D ∧ δ ≤ u z}) :
    ∀ z ∈ D, u z ≤ 0 := by
  intro x hx
  by_contra! hp
  let δ := u x / 2
  have hδ : 0 < δ := half_pos hp
  obtain ⟨R, _, hR⟩ := hb.exists_pos_norm_lt
  obtain ⟨ε, hε, hgap⟩ := exists_pos_mul_lt hδ (R^2)
  let q := fun z : ℂ => (0 : ℝ) + (-ε) * ‖z‖ ^ 2
  have hq (z : ℂ) : ContDiffAt ℝ ∞ q z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  let K : Set ℂ := {z | z ∈ D ∧ δ ≤ u z}
  have hx' : x ∈ K := ⟨hx, (half_lt_self hp).le⟩
  obtain ⟨y, hy, hm⟩ := (htr δ hδ).exists_isMaxOn ⟨x, hx'⟩
    (show ContinuousOn (fun z => u z - q z) K from fun z hz =>
      ((hu z hz.1).sub (hq z)).continuousAt.continuousWithinAt)
  have hy' : δ < u y := by
    have hxy : u x - q x ≤ u y - q y := hm hx'
    have hsmall := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg y) (hR y hy.1).le 2) hε.le).trans_lt hgap
    unfold q at hxy
    unfold δ at *
    linarith only [hxy, hsmall, mul_nonneg hε.le (sq_nonneg ‖x‖)]
  have hlocal : K ∈ 𝓝 y :=
    inter_mem (ho.mem_nhds hy.1) ((hu y hy.1).continuousAt.eventually (lt_mem_nhds hy')
      |>.mono fun _ hz => hz.le)
  have hmax := planarLap_at_max ((hu y hy.1).sub (hq y)) (hm.isLocalMax hlocal)
  rw [planarLap_sub (hu y hy.1) (hq y), planarLap_quadratic] at hmax
  linarith only [hmax, hε, hΔ y hy.1 (hδ.trans hy')]

/-- Compactness of each positive superlevel set follows from a one-sided
boundary estimate. The radius of the boundary neighborhood can vary with p. -/
theorem compact_positive_levels (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ContinuousOn u D)
    (htr : ∀ p ∈ frontier D, ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[D] p, u z < δ)
    (δ : ℝ) (hδ : 0 < δ) : IsCompact {z | z ∈ D ∧ δ ≤ u z} := by
  classical
  let K := {z | z ∈ D ∧ δ ≤ u z}
  have hsub : K ⊆ D := fun _ hz => hz.1
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset ?_) (hb.subset hsub)
  intro p hp
  have hf : ∃ᶠ z in 𝓝[D] p, δ ≤ u z := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.mp hp).mono fun _ hz => ⟨hz.2, hz.1⟩
  have hin : p ∈ D := by
    by_contra hout
    have hp' : p ∈ frontier D := by
      rw [ho.frontier_eq]
      exact ⟨closure_mono hsub hp, hout⟩
    exact hf ((htr p hp' δ hδ).mono fun _ h => not_le_of_gt h)
  refine ⟨hin, ?_⟩
  by_contra! h
  exact hf (((hu p hin).eventually (gt_mem_nhds h)).mono fun _ hh => not_le_of_gt hh)

/-- Comparison of lower and upper solutions of the Liouville equation with
an arbitrary weight |P|², including at its zeros. -/
theorem cone_compare_compact (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z) (hv : ∀ z ∈ D, ContDiffAt ℝ ∞ v z)
    (hlo : ∀ z ∈ D, 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z) ≤ planarLap u z)
    (hhi : ∀ z ∈ D, planarLap v z ≤ 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    (htr : ∀ δ : ℝ, 0 < δ → IsCompact {z | z ∈ D ∧ δ ≤ u z - v z}) :
    ∀ z ∈ D, u z ≤ v z := by
  have hΔ (z : ℂ) (hz : z ∈ D) (h : 0 < u z - v z) :
      0 ≤ planarLap (fun w => u w - v w) z := by
    rw [planarLap_sub (hu z hz) (hv z hz)]
    refine sub_nonneg.mpr ((hhi z hz).trans (le_trans ?_ (hlo z hz)))
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_pos.mp h).le zero_le_two))
      (by positivity)
  exact fun z hz => sub_nonpos.mp (planar_maximum ho hb
    (fun y hy => (hu y hy).sub (hv y hy)) hΔ htr z hz)

/-- Only limsup (u−v) ≤ 0 on the frontier is required. -/
theorem cone_compare (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z) (hv : ∀ z ∈ D, ContDiffAt ℝ ∞ v z)
    (hlo : ∀ z ∈ D, 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z) ≤ planarLap u z)
    (hhi : ∀ z ∈ D, planarLap v z ≤ 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    (htr : ∀ p ∈ frontier D, ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[D] p, u z - v z < δ) :
    ∀ z ∈ D, u z ≤ v z :=
  cone_compare_compact ho hb hu hv hlo hhi (compact_positive_levels ho hb
    (fun z hz => ((hu z hz).sub (hv z hz)).continuousAt.continuousWithinAt) htr)

/-- Uniqueness in §2 and on each surviving component in §9. The two
reduced logarithmic densities may have the same boundary blowup. -/
theorem cone_unique (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z) (hv : ∀ z ∈ D, ContDiffAt ℝ ∞ v z)
    (heu : ∀ z ∈ D, planarLap u z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z))
    (hev : ∀ z ∈ D, planarLap v z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    (htr : ∀ p ∈ frontier D, Tendsto (fun z => u z - v z) (𝓝[D] p) (𝓝 0)) :
    EqOn u v D := by
  intro z hz
  apply le_antisymm
  · exact cone_compare ho hb hu hv (fun w hw => (heu w hw).ge)
      (fun w hw => (hev w hw).le) (fun p hp _ hδ => (htr p hp).eventually (gt_mem_nhds hδ)) z hz
  · apply cone_compare ho hb hv hu (fun w hw => (hev w hw).ge)
      (fun w hw => (heu w hw).le) _ z hz
    intro p hp δ hδ
    filter_upwards [(htr p hp).eventually (lt_mem_nhds (neg_lt_zero.mpr hδ))] with w hw
    linarith

/-- The quadratic lower solution of §8. Given uniform bounds R on the
coordinate and M on the coefficient, the constant R² + log M works on
every component. -/
theorem cone_log_lower (ho : IsOpen D) {R M : ℝ} (hM : 0 < M)
    (hr : ∀ z ∈ D, ‖z‖ ≤ R) (hm : ∀ z ∈ D, ‖P z‖ ≤ M)
    (hv : ∀ z ∈ D, ContDiffAt ℝ ∞ v z)
    (hev : ∀ z ∈ D, planarLap v z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    (htr : ∀ p ∈ frontier D, Tendsto v (𝓝[D] p) atTop) :
    ∀ z ∈ D, ‖z‖ ^ 2 - (R^2 + Real.log M) ≤ v z := by
  let u := fun z : ℂ => -(R^2 + Real.log M) + 1 * ‖z‖ ^ 2
  have hu (z : ℂ) (_ : z ∈ D) : ContDiffAt ℝ ∞ u z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hupper (z : ℂ) (hz : z ∈ D) : u z ≤ -Real.log M := by
    unfold u
    linarith only [pow_le_pow_left₀ (norm_nonneg z) (hr z hz) 2]
  have hlo (z : ℂ) (hz : z ∈ D) :
      4 * ‖P z‖ ^ 2 * Real.exp (2 * u z) ≤ planarLap u z := by
    have hmul : ‖P z‖ * Real.exp (u z) ≤ 1 := by
      calc
        _ ≤ M * Real.exp (-Real.log M) := mul_le_mul (hm z hz)
          (Real.exp_le_exp.mpr (hupper z hz)) (Real.exp_pos _).le hM.le
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hM, mul_inv_cancel₀ hM.ne']
    have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hmul 2
    rw [mul_pow, pow_two (Real.exp _), one_pow] at hs
    rw [planarLap_quadratic, two_mul, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hfront (p : ℂ) (hp : p ∈ frontier D) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ z in 𝓝[D] p, u z - v z < δ := by
    filter_upwards [self_mem_nhdsWithin, (htr p hp).eventually (eventually_ge_atTop (-Real.log M))]
      with z hz hvz
    exact (sub_nonpos.mpr ((hupper z hz).trans hvz)).trans_lt hδ
  intro z hz
  have he : ‖z‖ ^ 2 - (R^2 + Real.log M) = u z := by unfold u; ring
  rw [he]
  exact cone_compare ho (isBounded_iff_forall_norm_le.mpr ⟨R, hr⟩) hu hv hlo
    (fun w hw => (hev w hw).le) hfront z hz

/-- Estimate (15) for the actual density. The factorization is a product
even at a cone point, so this statement entails no division by P. -/
theorem cone_lower_bound (ho : IsOpen D) {R M : ℝ} (hM : 0 < M)
    (hr : ∀ z ∈ D, ‖z‖ ≤ R) (hm : ∀ z ∈ D, ‖P z‖ ≤ M)
    (hv : ∀ z ∈ D, ContDiffAt ℝ ∞ v z)
    (hev : ∀ z ∈ D, planarLap v z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    {ρ : ℂ → ℝ} (hd : ∀ z ∈ D, ρ z = ‖P z‖ * Real.exp (v z))
    (htr : ∀ p ∈ frontier D, Tendsto ρ (𝓝[D] p) atTop) :
    ∀ z ∈ D, ‖P z‖ * Real.exp (‖z‖ ^ 2 - (R^2 + Real.log M)) ≤ ρ z := by
  have hfront (p : ℂ) (hp : p ∈ frontier D) : Tendsto v (𝓝[D] p) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [self_mem_nhdsWithin, (htr p hp).eventually (eventually_ge_atTop
      (M * Real.exp b))] with z hz hρ
    rw [hd z hz] at hρ
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left
      (hρ.trans (mul_le_mul_of_nonneg_right (hm z hz) (Real.exp_pos _).le)) hM)
  intro z hz
  rw [hd z hz]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (cone_log_lower ho hM hr hm hv hev hfront z hz)) (norm_nonneg _)

/-- A smooth reference profile that satisfies the equation off a compact
core has bounded residual, even when the profile blows up at the frontier. -/
theorem cone_core_residual {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ D)
    (hP : ContinuousOn P K) (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z)
    (he : ∀ z ∈ D, z ∉ K → planarLap u z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z)) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ∈ D,
      |planarLap u z - 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z)| ≤ 4 * A := by
  have hl : ContinuousOn (planarLap u) K := by
    intro z hz
    have h (w : ℂ) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun t => fderiv ℝ u t w) y w) z :=
      ((((hu z (hs hz)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        ).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ((h 1).add (h Complex.I)).continuousAt.continuousWithinAt
  have hcu : ContinuousOn u K := fun z hz => (hu z (hs hz)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun z =>
      |planarLap u z - 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z)|) K :=
    (hl.sub ((continuousOn_const.mul (hP.norm.pow 2)).mul
      (continuousOn_const.mul hcu).rexp)).abs
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
  by_cases h : z ∈ K
  · exact (hB (mem_image_of_mem _ h)).trans
      (by linarith only [le_max_left B (1 : ℝ), le_max_right B (1 : ℝ)])
  · rw [he z hz h, sub_self, abs_zero]
    positivity

/-- A pair of barriers with a common smooth reference and a quadratic error. -/
structure ConeBarriersAt (P : ℂ → ℂ) (u lo hi : ℂ → ℝ) (A R : ℝ) (z : ℂ) : Prop where
  smoothLo : ContDiffAt ℝ ∞ lo z
  smoothHi : ContDiffAt ℝ ∞ hi z
  valueLo : lo z = u z - A * (R^2 - ‖z‖^2)
  valueHi : hi z = u z + A * (R^2 - ‖z‖^2)
  lo_le : lo z ≤ u z
  le_hi : u z ≤ hi z
  lower : 4 * ‖P z‖ ^ 2 * Real.exp (2 * lo z) ≤ planarLap lo z
  upper : planarLap hi z ≤ 4 * ‖P z‖ ^ 2 * Real.exp (2 * hi z)

/-- Ordered lower and upper solutions for every Dirichlet truncation in
§2. Here u is the reference profile H₀ and A bounds a quarter of the
residual. The constants are independent of the truncation. -/
theorem cone_ordered_barriers {A R : ℝ} (ha : 0 ≤ A) (hr : ∀ z ∈ D, ‖z‖ ≤ R)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z)
    (he : ∀ z ∈ D, |planarLap u z - 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z)| ≤ 4 * A) :
    ∃ lo hi : ℂ → ℝ, ∀ z ∈ D, ConeBarriersAt P u lo hi A R z := by
  let q := fun z : ℂ => A * R^2 + (-A) * ‖z‖ ^ 2
  let r := fun z : ℂ => -(A * R^2) + A * ‖z‖ ^ 2
  refine ⟨fun z => u z - q z, fun z => u z - r z, fun z hz => ?_⟩
  have hq : ContDiffAt ℝ ∞ q z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hr' : ContDiffAt ℝ ∞ r z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hq' : q z = A * (R^2 - ‖z‖^2) := by unfold q; ring
  have hr'' : r z = -(A * (R^2 - ‖z‖^2)) := by unfold r; ring
  have hn := mul_nonneg ha (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hr z hz) 2))
  have hlo : u z - q z ≤ u z := by rw [hq']; exact sub_le_self _ hn
  have hhi : u z ≤ u z - r z := by rw [hr'', sub_neg_eq_add]; exact le_add_of_nonneg_right hn
  have hmono {x y : ℝ} (hxy : x ≤ y) :
      4 * ‖P z‖ ^ 2 * Real.exp (2 * x) ≤ 4 * ‖P z‖ ^ 2 * Real.exp (2 * y) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy zero_le_two)) (by positivity)
  refine ⟨(hu z hz).sub hq, (hu z hz).sub hr', by simp only [hq'], by simp only [hr'', sub_neg_eq_add],
    hlo, hhi, (hmono hlo).trans ?_, le_trans ?_ (hmono hhi)⟩
  · rw [planarLap_sub (hu z hz) hq, planarLap_quadratic]
    linarith only [(abs_le.mp (he z hz)).1]
  · rw [planarLap_sub (hu z hz) hr', planarLap_quadratic]
    linarith only [(abs_le.mp (he z hz)).2]

/-- The barriers bound every solution on every open truncation with data H₀. -/
theorem cone_truncation_bound {A R : ℝ} (ha : 0 ≤ A) (hr : ∀ z ∈ D, ‖z‖ ≤ R)
    (hu : ∀ z ∈ D, ContDiffAt ℝ ∞ u z)
    (he : ∀ z ∈ D, |planarLap u z - 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z)| ≤ 4 * A)
    {T : Set ℂ} (ho : IsOpen T) (ht : T ⊆ D)
    (hv : ∀ z ∈ T, ContDiffAt ℝ ∞ v z)
    (hev : ∀ z ∈ T, planarLap v z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * v z))
    (htr : ∀ p ∈ frontier T, Tendsto (fun z => v z - u z) (𝓝[T] p) (𝓝 0)) :
    ∀ z ∈ T, |v z - u z| ≤ A * (R^2 - ‖z‖^2) := by
  obtain ⟨lo, hi, h⟩ := cone_ordered_barriers ha hr hu he
  have hb : Bornology.IsBounded T :=
    (isBounded_iff_forall_norm_le.mpr ⟨R,hr⟩).subset ht
  have hlo : ∀ z ∈ T, lo z ≤ v z := by
    apply cone_compare ho hb (fun z hz => (h z (ht hz)).smoothLo) hv
      (fun z hz => (h z (ht hz)).lower) (fun z hz => (hev z hz).le)
    intro p hp δ hδ
    filter_upwards [self_mem_nhdsWithin, (htr p hp).eventually
      (lt_mem_nhds (neg_lt_zero.mpr hδ))] with z hz hz'
    linarith only [hz', (h z (ht hz)).lo_le]
  have hhi : ∀ z ∈ T, v z ≤ hi z := by
    apply cone_compare ho hb hv (fun z hz => (h z (ht hz)).smoothHi)
      (fun z hz => (hev z hz).ge) (fun z hz => (h z (ht hz)).upper)
    intro p hp δ hδ
    filter_upwards [self_mem_nhdsWithin, (htr p hp).eventually (gt_mem_nhds hδ)]
      with z hz hz'
    linarith only [hz', (h z (ht hz)).le_hi]
  intro z hz
  have hy := h z (ht hz)
  exact abs_le.mpr ⟨by linarith only [hy.valueLo, hlo z hz],
    by linarith only [hy.valueHi, hhi z hz]⟩

end Levi.ConePencil
