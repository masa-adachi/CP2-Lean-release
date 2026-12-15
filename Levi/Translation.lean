import Levi.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Proposition 5.2. Uniform bounds for translations along plaques

An entire segment from x to x + h v must stay in the larger open set.
No assumptions on its boundary or on the translated functions outside
this set are needed. Translation invariance on the ambient space gives
the sharp constant one, also for Banach-valued functions.
-/

noncomputable section
namespace Levi.Transverse
open Filter Function MeasureTheory Set
open scoped Topology

private theorem unit_constant (a : ℝ) : (∫ _ in Ioc (0:ℝ) 1, a) = a := by
  rw [setIntegral_const, Real.volume_real_Ioc]
  norm_num

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cauchy–Schwarz on an interval of length one, by nonnegative variance. -/
private theorem unit_average {f : ℝ → F} (hf : ContinuousOn f (Icc 0 1)) :
    ‖∫ t in Ioc (0:ℝ) 1, f t‖ ^ 2 ≤ ∫ t in Ioc (0:ℝ) 1, ‖f t‖ ^ 2 := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let m := ∫ t, ‖f t‖ ∂ν
  have hi : Integrable (fun t => ‖f t‖) ν :=
    hf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi' : Integrable (fun t => ‖f t‖ ^ 2) ν :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  have h := integral_mono (((hi.const_mul (2*m)).sub (integrable_const (m^2)))) hi'
    (fun t => show 2*m * ‖f t‖ - m^2 ≤ ‖f t‖^2 by linarith only [sq_nonneg (m-‖f t‖)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul (2*m)) (integrable_const (m^2)), integral_const_mul,
    show (∫ _ : ℝ, m^2 ∂ν) = m^2 from unit_constant _] at h
  change 2*m*m - m^2 ≤ _ at h
  change m^2 ≤ _
  linarith only [h]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace F] {T S : Set X} {q : X → F} {h : ℝ} {v : X}

/-- Directional difference quotient estimate on a single segment. -/
theorem segment_estimate (ho : IsOpen T) (hq : ContDiffOn ℝ 1 q T)
    (hh : h ≠ 0) {x : X} (hx : ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T) :
    ‖h⁻¹ • (q (x + h • v) - q x)‖ ^ 2 ≤
      ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ q (x + t • (h • v)) v‖ ^ 2 := by
  let γ (t : ℝ) := x + t • (h • v)
  let f (t : ℝ) := fderiv ℝ q (γ t) v
  have hg : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hf : ContinuousOn f (Icc 0 1) :=
    ((hq.continuousOn_fderiv_of_isOpen ho le_rfl).comp hg.continuousOn hx).clm_apply
      continuousOn_const
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (q ∘ γ) (h • f t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hγ : HasDerivAt γ (h • v) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (h • v)).const_add x
    have hq' := (hq.differentiableOn le_rfl).differentiableAt (ho.mem_nhds (hx t ht))
    simpa only [map_smul] using hq'.hasFDerivAt.comp_hasDerivAt t hγ
  have hi : IntervalIntegrable (fun t => h • f t) volume (0:ℝ) 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hf.const_smul h)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le zero_le_one, integral_smul] at he
  simp only [Function.comp_apply,γ,zero_smul,one_smul,add_zero] at he
  rw [← he, inv_smul_smul₀ hh]
  exact unit_average hf

variable [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SFinite μ] [μ.IsAddRightInvariant]

/-- Integrating the translates over the unit interval preserves mass. -/
private theorem translate_average {g : X → ℝ} (hm : Measurable g)
    (hi : Integrable g μ) (w : X) :
    Integrable (fun x => ∫ t in Ioc (0:ℝ) 1, g (x + t • w)) μ ∧
    (∫ x, ∫ t in Ioc (0:ℝ) 1, g (x + t • w) ∂volume ∂μ) = ∫ x, g x ∂μ := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let G (x : X) (t : ℝ) := g (x + t • w)
  have hc : Continuous (fun p : X × ℝ => p.1 + p.2 • w) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hm' : Measurable (uncurry G) := hm.comp hc.measurable
  have hp : Integrable (uncurry G) (μ.prod ν) := by
    refine (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => hi.comp_add_right (t • w),?_⟩
    have he (t : ℝ) : (∫ x, ‖uncurry G (x,t)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ :=
      integral_add_right_eq_self (fun x => ‖g x‖) (t • w)
    simp_rw [he]
    exact integrable_const _
  refine ⟨hp.integral_prod_left, (integral_integral_swap hp).trans ?_⟩
  have he (t : ℝ) : (∫ x, G x t ∂μ) = ∫ x, g x ∂μ := integral_add_right_eq_self g (t • w)
  simp_rw [he]
  exact unit_constant _

/-- The estimate at the end of Proposition 5.2. Both integrability and
the bound independent of h are conclusions. The larger set T can exclude
any closed transverse set preserved by the translations. -/
theorem difference_quotient_L2 (hs : MeasurableSet S) (ho : IsOpen T)
    (hq : ContDiffOn ℝ 1 q T) (hh : h ≠ 0)
    (hseg : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T)
    (hi : IntegrableOn (fun x => ‖fderiv ℝ q x v‖ ^ 2) T μ) :
    IntegrableOn (fun x => ‖h⁻¹ • (q (x + h • v) - q x)‖ ^ 2) S μ ∧
      (∫ x in S, ‖h⁻¹ • (q (x + h • v) - q x)‖ ^ 2 ∂μ) ≤
        ∫ x in T, ‖fderiv ℝ q x v‖ ^ 2 ∂μ := by
  classical
  let g := T.indicator (fun x => ‖fderiv ℝ q x v‖ ^ 2)
  have hgc : ContinuousOn (fun x => ‖fderiv ℝ q x v‖ ^ 2) T :=
    ((hq.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).norm.pow 2
  have hgm : Measurable g := hgc.measurable_piecewise continuousOn_const ho.measurableSet
  have hgn (x : X) : 0 ≤ g x := indicator_nonneg (fun _ _ => sq_nonneg _) x
  obtain ⟨hgi,hint⟩ := translate_average hgm (hi.integrable_indicator ho.measurableSet) (h • v)
  have hsub : S ⊆ T := fun x hx => by
    simpa using hseg x hx 0 (left_mem_Icc.mpr zero_le_one)
  have hmap : MapsTo (fun x => x + h • v) S T := fun x hx => by
    simpa using hseg x hx 1 (right_mem_Icc.mpr zero_le_one)
  have hqc : ContinuousOn (fun x => ‖h⁻¹ • (q (x + h • v) - q x)‖ ^ 2) S :=
    (((hq.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmap).sub
      (hq.continuousOn.mono hsub)).const_smul h⁻¹).norm.pow 2
  have hb : ∀ᵐ x ∂μ.restrict S, ‖h⁻¹ • (q (x + h • v) - q x)‖ ^ 2 ≤
      ∫ t in Ioc (0:ℝ) 1, g (x + t • (h • v)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    refine (segment_estimate ho hq hh (hseg x hx)).trans_eq
      (setIntegral_congr_fun measurableSet_Ioc ?_)
    intro t ht
    exact (indicator_of_mem (hseg x hx t (Ioc_subset_Icc_self ht)) (fun y => ‖fderiv ℝ q y v‖ ^ 2)).symm
  have hqi := hgi.integrableOn (s := S) |>.mono' (hqc.aestronglyMeasurable hs)
    (by filter_upwards [hb] with x hx; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨hqi, (integral_mono_ae hqi hgi.integrableOn hb).trans ?_⟩
  exact (setIntegral_le_integral hgi (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => hgn _)).trans_eq
      (hint.trans (integral_indicator ho.measurableSet))

theorem test_bound {C k : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (u w a b z : ℝ) :
    ‖derivativeTest k C u w a b z‖ ≤
      k * (u^2+w^2) + C * (u^2+w^2+(a^2+b^2)+2*z^2) := by
  rw [derivativeTest, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ k * (u^2+w^2) by positivity),
    abs_of_nonneg (show 0 ≤ C * ((|u|+|z|) * (|a|+|z|) + |w| * |b|) by positivity)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [sq_nonneg (|u|-|a|), sq_nonneg (|u|-|z|), sq_nonneg (|z|-|a|),
    sq_nonneg (|w|-|b|), sq_nonneg w, sq_nonneg b, sq_abs u, sq_abs a, sq_abs z,
    sq_abs w, sq_abs b]

/-- Apply the difference estimate to the cutoff error in the weak test.
Here z is bounded in absolute value by a fixed multiple of the difference
quotient, for example z = |∇χ| wₕ. The two uniform L² hypotheses on z
in `derivative_energy` follow from the directional energy in the larger box. -/
theorem derivative_energy_of_translations
    {r : ℕ → ℝ} {u w z : ℕ → X → ℝ} {a b U V : X → ℝ} {k C D : ℝ}
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 1 q T)
    (hr : ∀ n, r n ≠ 0)
    (hseg : ∀ n, ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (r n • v) ∈ T)
    (hdir : IntegrableOn (fun x => ‖fderiv ℝ q x v‖ ^ 2) T μ)
    (hz : ∀ n, AEStronglyMeasurable (z n) (μ.restrict S))
    (hb : ∀ n, ∀ x ∈ S, |z n x| ≤ D * ‖(r n)⁻¹ • (q (x + r n • v) - q x)‖)
    (hk : 0 < k) (hc : 0 ≤ C)
    (hab : IntegrableOn (fun x => a x ^ 2 + b x ^ 2) S μ)
    (hd : ∀ n, IntegrableOn (fun x => u n x ^ 2 + w n x ^ 2) S μ)
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => derivativeTest k C (u n x) (w n x)
      (a x) (b x) (z n x)) (μ.restrict S))
    (hw : ∀ n, ∫ x in S, derivativeTest k C (u n x) (w n x) (a x) (b x) (z n x) ∂μ ≤ 0)
    (ht : ∀ᵐ x ∂μ.restrict S, Tendsto (fun n => u n x) atTop (𝓝 (U x)) ∧
      Tendsto (fun n => w n x) atTop (𝓝 (V x))) :
    IntegrableOn (fun x => U x ^ 2 + V x ^ 2) S μ := by
  let B := D^2 * ∫ x in T, ‖fderiv ℝ q x v‖ ^ 2 ∂μ
  have he (n : ℕ) : IntegrableOn (fun x => z n x ^ 2) S μ ∧
      (∫ x in S, z n x ^ 2 ∂μ) ≤ B := by
    obtain ⟨hf,hf'⟩ := difference_quotient_L2 hs ho hq (hr n) (hseg n) hdir
    have hle : ∀ᵐ x ∂μ.restrict S, z n x ^ 2 ≤
        D^2 * ‖(r n)⁻¹ • (q (x + r n • v) - q x)‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hs] with x hx
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb n x hx) 2
    have hfi := Integrable.const_mul hf (D^2)
    have hzi := hfi.mono' ((hz n).pow 2) (by
      filter_upwards [hle] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx)
    refine ⟨hzi, (integral_mono_ae hzi hfi hle).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf' (sq_nonneg _)
  refine derivative_energy hk hc hab (fun n => (he n).1) (fun n => (he n).2) hd ?_ hw ht
  intro n
  have hj := (Integrable.const_mul (hd n) k).add (((Integrable.add (hd n) hab).add
    (Integrable.const_mul (he n).1 2)).const_mul C)
  exact hj.mono' (hmeas n) (Eventually.of_forall fun x => test_bound hk hc _ _ _ _ _)

/-- The translation quotient with signed nonzero real step. -/
def plaqueDiff (q : X → F) (v : X) (h : ℝ) (x : X) :=
  h⁻¹ • (q (x + h • v) - q x)

omit [CompleteSpace F] [MeasurableSpace X] [BorelSpace X] in
theorem plaqueDiff_limit {r : ℕ → ℝ} {x : X} (hq : DifferentiableAt ℝ q x)
    (hr : Tendsto r atTop (𝓝[≠] 0)) (v : X) :
    Tendsto (fun n => plaqueDiff q v (r n) x) atTop (𝓝 (fderiv ℝ q x v)) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hdq : DifferentiableAt ℝ q (x + (0:ℝ) • v) := by simpa
  simpa [plaqueDiff, Function.comp_def] using
    (hdq.hasFDerivAt.comp_hasDerivAt 0 hd).tendsto_slope_zero.comp hr

omit [CompleteSpace F] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_plaqueDiff (hsub : S ⊆ T) (hm : MapsTo (fun x => x + h • v) S T)
    (hq : ContinuousOn q T) : ContinuousOn (plaqueDiff q v h) S :=
  ((hq.comp (continuous_id.add continuous_const).continuousOn hm).sub
    (hq.mono hsub)).const_smul h⁻¹

omit [CompleteSpace F] [SFinite μ] in
theorem fixed_step {χ : X → ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ T) (hm : MapsTo (fun x => x + h • v) S T)
    (hχ : ContinuousOn χ S) (hχb : ∀ x ∈ S, |χ x| ≤ 1) (hq : ContinuousOn q T)
    (hi : IntegrableOn (fun x => ‖q x‖^2) T μ) :
    IntegrableOn (fun x => (χ x * ‖plaqueDiff q v h x‖)^2) S μ := by
  have ht : IntegrableOn (fun x => ‖q (x + h • v)‖^2) S μ :=
    (((measurePreserving_add_right μ (h • v)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (h • v)).measurableEmbedding).mpr hi).mono_set hm
  have hc := continuous_plaqueDiff hsub hm hq
  have hj := (Integrable.add ht (hi.mono_set hsub)).const_mul (‖h⁻¹‖^2*2)
  refine hj.mono' (((hχ.mul hc.norm).pow 2).aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have hh : χ x ^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hχb x hx) 2
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) hh)
  rw [plaqueDiff, norm_smul, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by linarith only [sq_nonneg (‖q (x + h • v)‖ - ‖q x‖)])

/-- Weak test expression with the actual translated fields and weights.
Dropping |χ| ≤ 1 on the two data terms only increases the error bound. -/
def plaqueTest (q : X → F) (v : X) (χ dχ ρ : X → ℝ) (k C h : ℝ) (x : X) :=
  derivativeTest k C (χ x * ‖plaqueDiff (fderiv ℝ q) v h x‖)
    (χ x * ‖plaqueDiff (fun y => ρ y • q y) v h x‖)
    ‖fderiv ℝ q x‖ ‖ρ x • q x‖ (dχ x * ‖plaqueDiff q v h x‖)

/-- Proposition 5.2 after passing to the weak tests. The first-order data
(5.1), the invariance of ρ under plaque translation and C² regularity
suffice to discharge all the fixed-step energy and limit conditions. -/
theorem plaque_energy {r : ℕ → ℝ} {χ dχ ρ : X → ℝ} {k C D : ℝ}
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (hr : ∀ n, r n ≠ 0) (hr0 : Tendsto r atTop (𝓝[≠] 0))
    (hseg : ∀ n, ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (r n • v) ∈ T)
    (hχ : ContinuousOn χ S) (hχb : ∀ x ∈ S, |χ x| ≤ 1)
    (hdχ : ContinuousOn dχ S) (hdχb : ∀ x ∈ S, |dχ x| ≤ D)
    (hρ : ContinuousOn ρ T) (hρv : ∀ n, ∀ x ∈ S, ρ (x + r n • v) = ρ x)
    (hgrad : IntegrableOn (fun x => ‖fderiv ℝ q x‖ ^ 2) T μ)
    (hpot : IntegrableOn (fun x => ‖ρ x • q x‖ ^ 2) T μ)
    (hk : 0 < k) (hc : 0 ≤ C)
    (hw : ∀ n, ∫ x in S, plaqueTest q v χ dχ ρ k C (r n) x ∂μ ≤ 0) :
    IntegrableOn (fun x => (χ x * ‖fderiv ℝ (fderiv ℝ q) x v‖)^2 +
      (χ x * ‖ρ x • fderiv ℝ q x v‖)^2) S μ := by
  have hsub : S ⊆ T := fun x hx => by simpa using hseg 0 x hx 0 (left_mem_Icc.mpr zero_le_one)
  have hm (n : ℕ) : MapsTo (fun x => x + r n • v) S T := fun x hx => by
    simpa using hseg n x hx 1 (right_mem_Icc.mpr zero_le_one)
  have hq' : ContDiffOn ℝ 1 q T := hq.of_le (by norm_num)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ q) T := hq.fderiv_of_isOpen ho (by norm_num)
  have hdir : IntegrableOn (fun x => ‖fderiv ℝ q x v‖^2) T μ := by
    apply (Integrable.mul_const hgrad (‖v‖^2)).mono'
      (((hD.continuousOn.clm_apply continuousOn_const).norm.pow 2).aestronglyMeasurable
        ho.measurableSet)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ q x).le_opNorm v) 2
  refine derivative_energy_of_translations
    (u := fun n x => χ x * ‖plaqueDiff (fderiv ℝ q) v (r n) x‖)
    (w := fun n x => χ x * ‖plaqueDiff (fun y => ρ y • q y) v (r n) x‖)
    (z := fun n x => dχ x * ‖plaqueDiff q v (r n) x‖) (D := D)
    hs ho hq' hr hseg hdir ?_ ?_ hk hc
    (Integrable.add (hgrad.mono_set hsub) (hpot.mono_set hsub)) ?_ ?_ hw ?_
  · intro n
    have hpd := continuous_plaqueDiff hsub (hm n) hq.continuousOn
    exact (hdχ.mul hpd.norm).aestronglyMeasurable hs
  · intro n x hx
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hdχb x hx) (norm_nonneg _)
  · intro n
    exact Integrable.add (fixed_step hs hsub (hm n) hχ hχb hD.continuousOn hgrad)
      (fixed_step hs hsub (hm n) hχ hχb (hρ.smul hq.continuousOn) hpot)
  · intro n
    have hu := hχ.mul (continuous_plaqueDiff hsub (hm n) hD.continuousOn).norm
    have hw' := hχ.mul (continuous_plaqueDiff hsub (hm n) (hρ.smul hq.continuousOn)).norm
    have hz := hdχ.mul (continuous_plaqueDiff hsub (hm n) hq.continuousOn).norm
    have ha := (hD.continuousOn.mono hsub).norm
    have hb := ((hρ.smul hq.continuousOn).mono hsub).norm
    exact (((continuousOn_const (c := k)).mul ((hu.pow 2).add (hw'.pow 2))).sub
      ((continuousOn_const (c := C)).mul (((hu.abs.add hz.abs).mul (ha.abs.add hz.abs)).add
        (hw'.abs.mul hb.abs)))).aestronglyMeasurable hs
  · filter_upwards [ae_restrict_mem hs] with x hx
    have ht := ho.mem_nhds (hsub hx)
    have hg := plaqueDiff_limit ((hD.differentiableOn le_rfl).differentiableAt ht) hr0 v
    have hv := plaqueDiff_limit ((hq'.differentiableOn le_rfl).differentiableAt ht) hr0 v
    refine ⟨hg.norm.const_mul _, ((hv.const_smul (ρ x)).norm.const_mul (χ x)).congr ?_⟩
    intro n
    simp only [plaqueDiff, hρv n x hx, ← smul_sub, smul_comm (ρ x) (r n)⁻¹]

end Levi.Transverse
