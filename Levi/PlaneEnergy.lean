import Levi.Truncate
import Levi.Plane
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local energy from the transverse curvature equation

We integrate the two partial derivatives of the compactly supported
flux χ² F(h) ∇h. The truncation F vanishes near zero, so every such
flux extends as a C¹ field across the deleted set. Adding a fixed
integrable error makes its divergence nonnegative for Fatou's lemma.
-/
noncomputable section
namespace Levi.Transverse
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace PlaneEnergy
variable {U Ω V : Set ℂ} {χ h ρ : ℂ → ℝ} {x : ℂ}

private theorem cutoff (hU : IsOpen U) (hV : IsCompact V) (hs : V ⊆ U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ V, χ x = 1) := by
  obtain ⟨L,hL,hi,hu⟩ := exists_compact_between hV hU hs
  obtain ⟨g,hz,hg,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    isOpen_interior.isClosed_compl hV.isClosed (disjoint_compl_left.mono_right hi)
  have hh : tsupport g ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro y hy
    exact interior_subset (by_contra fun hn => hy (hz.self_of_nhdsSet y hn))
  exact ⟨g,(contMDiff_iff_contDiff.mp g.contMDiff).of_le (by simp),
    hL.of_isClosed_subset (isClosed_tsupport g) hh, hh.trans hu,hg.self_of_nhdsSet⟩

private theorem bound_norm (L : ℂ →L[ℝ] ℝ) :
    ‖L‖^2 ≤ 2 * (L 1 ^ 2 + L Complex.I ^ 2) := by
  have hb : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro y
    have hy : y.re • (1:ℂ) + y.im • Complex.I = y := by
      simp only [Complex.real_smul,mul_one,Complex.re_add_im]
    calc
      ‖L y‖ = ‖y.re • L 1 + y.im • L Complex.I‖ := by rw [← map_smul, ← map_smul, ← map_add,hy]
      _ ≤ ‖y.re • L 1‖ + ‖y.im • L Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul,
          Real.norm_eq_abs y.im,mul_comm |L 1|,mul_comm ‖L Complex.I‖]
        exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hs
  nlinarith only [hs,sq_nonneg (|L 1| - |L Complex.I|),sq_abs (L 1),sq_abs (L Complex.I)]

private def dir (h : ℂ → ℝ) (v x : ℂ) := fderiv ℝ h x v

private theorem dir_int (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (v : ℂ) :
    Integrable (dir h v) volume ∧ (∫ x, dir h v x) = 0 := by
  have hi : Integrable (dir h v) volume := by
    apply ((hd.continuous_fderiv le_rfl).clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
    apply (hc.fderiv ℝ).mono
    intro y hy h0
    exact hy (by simp [h0])
  have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℂ)) (f := fun _ => (1:ℝ)) (g := h) (v := v)
    (by simp) (by simpa [dir] using hi)
    (by simpa using hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (differentiable_const _) (hd.differentiable le_rfl)
  exact ⟨hi,by simpa [dir] using hz⟩

private def flux (χ h : ℂ → ℝ) (F : ℝ → ℝ) (v x : ℂ) :=
  (χ x * χ x) * (F (h x)) * dir h v x

private def div (χ h : ℂ → ℝ) (F : ℝ → ℝ) (x : ℂ) :=
  dir (flux χ h F 1) 1 x + dir (flux χ h F Complex.I) Complex.I x

private def err (χ : ℂ → ℝ) (C : ℝ) (x : ℂ) :=
  2 * C ^ 2 * (dir χ 1 x ^ 2 + dir χ Complex.I x ^ 2)

private theorem err_int (hd : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (C : ℝ) :
    Integrable (err χ C) volume := by
  have hd' (v : ℂ) : Continuous (dir χ v) :=
    (hd.continuous_fderiv le_rfl).clm_apply continuous_const
  unfold err
  apply (continuous_const.mul (((hd' 1).pow 2).add ((hd' Complex.I).pow 2))).integrable_of_hasCompactSupport
  apply (hc.fderiv ℝ).mono
  intro y hy h0
  exact hy (by simp [dir,h0])

private theorem err_nonneg (χ : ℂ → ℝ) (C : ℝ) (x : ℂ) : 0 ≤ err χ C x := by
  unfold err
  positivity

private theorem off_support (hx : x ∉ tsupport χ) (F : ℝ → ℝ) : div χ h F x = 0 := by
  have hz (v : ℂ) : fderiv ℝ (flux χ h F v) x = 0 := by
    refine ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [flux,hy]
  simp [div,dir,hz]

private theorem dir_formula {F : ℝ → ℝ} (hχ : DifferentiableAt ℝ χ x)
    (hh : ContDiffAt ℝ 2 h x) (hf : DifferentiableAt ℝ F (h x)) (v : ℂ) :
    dir (flux χ h F v) v x =
      2 * χ x * dir χ v x * F (h x) * dir h v x +
      χ x ^ 2 * deriv F (h x) * dir h v x ^ 2 +
      χ x ^ 2 * F (h x) * dir (dir h v) v x := by
  have hh' := hh.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (dir h v) x :=
    ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have hc := hf.hasDerivAt.comp_hasFDerivAt x hh'.hasFDerivAt
  change fderiv ℝ (fun y => χ y * χ y * (F ∘ h) y * dir h v y) x v = _
  rw [fderiv_mul ((hχ.mul hχ).mul hc.differentiableAt) hd,
    fderiv_mul (hχ.mul hχ) hc.differentiableAt, fderiv_mul hχ hχ,hc.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply,dir]
  ring

private theorem flux_safe {a b u c y t : ℝ} (hy : y ^ 2 ≤ u ^ 2 * t) (ht : 0 ≤ t)
    (hc : |u| ≤ c) :
    0 ≤ 2 * a * b * y + a^2 * t / 2 + 2 * c^2 * b^2 := by
  have h₀ : y ^ 2 ≤ c ^ 2 * t := hy.trans (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2) ht)
  rcases ht.eq_or_lt with h|h
  · have hz : y = 0 := by nlinarith [h₀]
    rw [← h,hz]
    simp
    positivity
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith only [sq_nonneg (a * t + 2 * b * y),
    mul_le_mul_of_nonneg_left h₀ (sq_nonneg b)]

private theorem dir_safe {a b d u c y t : ℝ} (hy : y ^ 2 ≤ u ^ 2 * t) (ht : 0 ≤ t)
    (hc : |u| ≤ c) :
    (a * d)^2 * t / 2 ≤ 2*a*b*y*d + a^2*t*d^2 + 2*c^2*b^2 := by
  linarith only [flux_safe (a := a*d) (b := b) hy ht hc]

private theorem lower {F : ℝ → ℝ} {c : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hh : ContDiffAt ℝ 2 h x)
    (hf : DifferentiableAt ℝ F (h x)) (he : planarLap h x = ρ x ^ 2 * reaction (h x))
    (hc : |h x| ≤ c)
    (hy : F (h x) ^2 ≤ h x ^2 * deriv F (h x)) (hd : 0 ≤ deriv F (h x)) :
    ((χ x * dir h 1 x)^2 + (χ x * dir h Complex.I x)^2) * deriv F (h x) / 2 +
      (χ x)^2 * ρ x ^2 * (reaction (h x) * F (h x)) ≤ div χ h F x + err χ c x := by
  have h₁ := dir_safe (a := χ x) (b := dir χ 1 x) (d := dir h 1 x) hy hd hc
  have h₂ := dir_safe (a := χ x) (b := dir χ Complex.I x) (d := dir h Complex.I x) hy hd hc
  have hd' : dir (dir h 1) 1 x + dir (dir h Complex.I) Complex.I x = ρ x^2 * reaction (h x) := he
  rw [div,err,dir_formula hχ hh hf,dir_formula hχ hh hf]
  linarith only [h₁,h₂,congrArg (fun v => χ x ^ 2 * F (h x) * v) hd']

private theorem mixed (ε u : ℝ) : 0 ≤ reaction u * cutTest ε u := by
  by_cases hz : u = 0
  · simp [hz,reaction]
  have hr := (show 0 ≤ 2 * kappa |u| * u ^ 2 by
    have := kappa_pos |u|
    positivity).trans (reaction_coercivity le_rfl)
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hz)
  linarith only [mul_nonneg hr (cutTest_sign ε u)]

private theorem local_zero {ε : ℝ} (he : 0 < ε) (hc : ContinuousAt h x)
    (hz : h x = 0) (v : ℂ) :
    flux χ h (cutTest ε) v =ᶠ[𝓝 x] fun _ => 0 := by
  have hb : |h x| < ε := by simpa [hz] using he
  filter_upwards [hc.abs.eventually_lt_const hb] with y hy
  simp [flux,cutTest_zero hy.le]

private theorem div_zero {ε : ℝ} (he : 0 < ε) (hc : ContinuousAt h x)
    (hz : h x = 0) : div χ h (cutTest ε) x = 0 := by
  have hd (v : ℂ) := (local_zero (χ := χ) he hc hz v).fderiv_eq (𝕜 := ℝ)
  simp [div,dir,hd]

private theorem flux_compact (hc : HasCompactSupport χ) (h : ℂ → ℝ)
    (F : ℝ → ℝ) (v : ℂ) : HasCompactSupport (flux χ h F v) := by
  apply hc.mono
  intro y hy hz
  exact hy (by simp [flux,hz])

/-- Data after giving h the value zero on the deleted set. -/
private structure Patch (χ h ρ : ℂ → ℝ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  compact : HasCompactSupport χ
  cont : ∀ x ∈ tsupport χ, ContinuousAt h x
  bound : ∀ x ∈ tsupport χ, |h x| ≤ c
  local_reg : ∀ x ∈ tsupport χ, h x ≠ 0 →
    ContDiffAt ℝ 2 h x ∧ planarLap h x = ρ x ^ 2 * reaction (h x)

namespace Patch
variable {c ε : ℝ} (P : Patch χ h ρ c)
include P

private theorem flux_smooth (he : 0 < ε) (v : ℂ) :
    ContDiff ℝ 1 (flux χ h (cutTest ε) v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · by_cases hz : h x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (local_zero he (P.cont x hx) hz v)
    · have hh := (P.local_reg x hx hz).1
      have hd : ContDiffAt ℝ 1 (dir h v) x :=
        (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have hf := ((cutTest_smooth ε).of_le (m := 1) (by simp)).contDiffAt.comp x
        (hh.of_le (by norm_num))
      exact ((P.smooth.contDiffAt.mul P.smooth.contDiffAt).mul hf).mul hd
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [flux,hy]

private theorem div_int (he : 0 < ε) :
    Integrable (div χ h (cutTest ε)) volume ∧ (∫ x, div χ h (cutTest ε) x) = 0 := by
  have hv (v : ℂ) := dir_int (P.flux_smooth he v) (flux_compact P.compact h _ v) v
  refine ⟨(hv 1).1.add (hv Complex.I).1,?_⟩
  simp only [div,integral_add (hv 1).1 (hv Complex.I).1,(hv 1).2,(hv Complex.I).2, zero_add]

private theorem nonneg (he : 0 < ε) (x : ℂ) : 0 ≤ div χ h (cutTest ε) x + err χ c x := by
  by_cases hx : x ∈ tsupport χ
  · by_cases hz : h x = 0
    · rw [div_zero he (P.cont x hx) hz,zero_add]
      exact err_nonneg _ _ _
    obtain ⟨hh,heq⟩ := P.local_reg x hx hz
    apply le_trans _ (lower (P.smooth.differentiable le_rfl x) hh
      ((cutTest_smooth ε).differentiable (by simp) (h x)) heq (P.bound x hx)
      (cutTest_sq _ _) (cutTest_deriv_nonneg _ _))
    exact add_nonneg (div_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (cutTest_deriv_nonneg _ _)) (by norm_num))
      (mul_nonneg (by positivity) (mixed _ _))
  · rw [off_support hx,zero_add]
    exact err_nonneg _ _ _

private def limit (χ h : ℂ → ℝ) (c : ℝ) (x : ℂ) :=
  (if h x = 0 then 0 else div χ h id x) + err χ c x

private theorem limit_eventually (x : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      div χ h (cutTest (1/(n+1:ℝ))) x + err χ c x = limit χ h c x := by
  unfold limit
  by_cases hx : x ∈ tsupport χ
  · by_cases hz : h x = 0
    · exact Eventually.of_forall fun n => by
        rw [div_zero (by positivity) (P.cont x hx) hz,if_pos hz]
    rw [if_neg hz]
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt_const (abs_pos.mpr hz)] with n hn
    obtain ⟨hd,hv⟩ := cutTest_exact (by positivity) hn
    have hh := (P.local_reg x hx hz).1
    have hχ := P.smooth.differentiable le_rfl x
    have eq (v : ℂ) :
        dir (flux χ h (cutTest (1/(n+1:ℝ))) v) v x = dir (flux χ h id v) v x := by
      rw [dir_formula hχ hh ((cutTest_smooth _).differentiable (by simp) _),
        dir_formula hχ hh differentiableAt_id,hd,hv,id_eq,deriv_id]
    rw [div,div,eq,eq]
  · exact Eventually.of_forall fun _ => by simp [off_support hx]

private theorem limit_integrable : Integrable (limit χ h c) volume := by
  have he (n : ℕ) : 0 < 1/(n+1:ℝ) := by positivity
  have hi := err_int P.smooth P.compact c
  apply finite_energy_of_limit (d := fun (n : ℕ) x =>
    div χ h (cutTest (1/(n+1:ℝ))) x + err χ c x) (B := ∫ x, err χ c x)
  · exact fun n => (P.div_int (he n)).1.add hi
  · exact fun n => P.nonneg (he n)
  · intro n
    rw [integral_add (P.div_int (he n)).1 hi,(P.div_int (he n)).2,zero_add]
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((P.limit_eventually x).mono fun _ heq => heq.symm)

private theorem limit_lower {x : ℂ} (hx : χ x = 1)
    (hz : h x = 0 → fderiv ℝ h x = 0) :
    min (1/4:ℝ) (2*kappa c) * (‖fderiv ℝ h x‖^2 + (ρ x * h x)^2) ≤ limit χ h c x := by
  have hy : x ∈ tsupport χ := subset_tsupport χ (show χ x ≠ 0 by rw [hx]; exact one_ne_zero)
  by_cases h₀ : h x = 0
  · simpa [hz h₀,h₀,limit] using err_nonneg χ c x
  obtain ⟨hh,he⟩ := P.local_reg x hy h₀
  have hl := lower (P.smooth.differentiable le_rfl x) hh
    (differentiableAt_id (𝕜 := ℝ) (x := h x)) he (P.bound x hy)
    (by simp) (by simp)
  simp only [hx,one_mul,one_pow,deriv_id,id_eq,mul_one] at hl
  rw [limit,if_neg h₀,mul_add]
  apply le_trans _ hl
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    unfold dir
    linarith only [bound_norm (fderiv ℝ h x)]
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (reaction_coercivity (P.bound x hy)) (sq_nonneg _)

end Patch

private theorem lap_congr {g : ℂ → ℝ} (hc : h =ᶠ[𝓝 x] g) :
    planarLap h x = planarLap g x := by
  have he (v : ℂ) : dir h v =ᶠ[𝓝 x] dir g v :=
    (hc.fderiv (𝕜 := ℝ)).mono fun _ hx => DFunLike.congr_fun hx v
  exact congrArg₂ (· + ·)
    (DFunLike.congr_fun ((he 1).fderiv_eq (𝕜 := ℝ)) 1)
    (DFunLike.congr_fun ((he Complex.I).fderiv_eq (𝕜 := ℝ)) Complex.I)

private theorem extend (hx : x ∉ Ω) (ht : Tendsto h (𝓝[Ω] x) (𝓝 0)) :
    ContinuousAt (Ω.indicator h) x := by
  change Tendsto _ _ _
  rw [indicator_of_not_mem hx]
  have hf : Tendsto (Ω.indicator h) (𝓝[Ω] x) (𝓝 0) :=
    ht.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (indicator_of_mem hy h).symm)
  have hg : Tendsto (Ω.indicator h) (𝓝[Ωᶜ] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hy =>
      (indicator_of_not_mem hy h).symm)
  simpa only [← nhdsWithin_union,union_compl_self,nhdsWithin_univ] using
    (tendsto_sup.mpr ⟨hf,hg⟩)

end PlaneEnergy

open PlaneEnergy

/-- Lemma 3.2, the local integral conclusion of (3.3) from (3.4).
No regularity or size assumption is made on the deleted set U ∖ Ω. -/
theorem plane_energy {U Ω V : Set ℂ} {h ρ : ℂ → ℝ} (hU : IsOpen U) (ho : IsOpen Ω)
    (hV : IsCompact V) (hs : V ⊆ U) (hh : ContDiffOn ℝ 2 h (U ∩ Ω))
    (hr : ContinuousOn ρ (U ∩ Ω))
    (he : ∀ x ∈ U ∩ Ω, planarLap h x = ρ x ^ 2 * reaction (h x))
    (ht : ∀ p ∈ U \ Ω, Tendsto h (𝓝[Ω] p) (𝓝 0)) :
    IntegrableOn (fun x => ‖fderiv ℝ h x‖ ^ 2 + (ρ x * h x) ^ 2) (V ∩ Ω) volume := by
  obtain ⟨χ,hd,hc,hu,h1⟩ := cutoff hU hV hs
  let H := Ω.indicator h
  have heq {x : ℂ} (hx : x ∈ Ω) : H =ᶠ[𝓝 x] h := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hcont (x : ℂ) (hx : x ∈ tsupport χ) : ContinuousAt H x := by
    by_cases hy : x ∈ Ω
    · exact (hh.contDiffAt ((hU.inter ho).mem_nhds ⟨hu hx,hy⟩)).continuousAt.congr (heq hy).symm
    · exact PlaneEnergy.extend hy (ht x ⟨hu hx,hy⟩)
  obtain ⟨c,hb⟩ := hc.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn H (tsupport χ) from fun x hx => (hcont x hx).continuousWithinAt)
  have P : Patch χ H ρ c := by
    refine ⟨hd,hc,hcont,fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx,?_⟩
    intro x hx hz
    have hy : x ∈ Ω := by_contra fun hn => hz (indicator_of_not_mem hn _)
    have h' : x ∈ U ∩ Ω := ⟨hu hx,hy⟩
    refine ⟨(hh.contDiffAt ((hU.inter ho).mem_nhds h')).congr_of_eventuallyEq (heq hy),?_⟩
    rw [lap_congr (heq hy),(heq hy).eq_of_nhds,he x h']
  have hv : V ∩ Ω ⊆ U ∩ Ω := inter_subset_inter hs Subset.rfl
  have hm := hV.measurableSet.inter ho.measurableSet
  have hmeas : ContinuousOn (fun x => ‖fderiv ℝ h x‖ ^ 2 + (ρ x * h x) ^ 2) (U ∩ Ω) :=
    ((hh.continuousOn_fderiv_of_isOpen (hU.inter ho) (by norm_num)).norm.pow 2).add
      ((hr.mul hh.continuousOn).pow 2)
  have hk : 0 < min (1/4:ℝ) (2*kappa c) := lt_min (by norm_num) (mul_pos zero_lt_two (kappa_pos c))
  apply (P.limit_integrable.div_const (min (1/4:ℝ) (2*kappa c))).integrableOn.mono' ((hmeas.mono hv).aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae_restrict_of_subset hv
    (ae_deriv_zero (hU.inter ho) (hh.differentiableOn (by norm_num)))] with x hx hz
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),le_div_iff₀ hk,mul_comm]
  have hL := P.limit_lower (h1 x hx.1)
  rw [(heq hx.2).eq_of_nhds,(heq hx.2).fderiv_eq (𝕜 := ℝ)] at hL
  exact hL hz

end Levi.Transverse
