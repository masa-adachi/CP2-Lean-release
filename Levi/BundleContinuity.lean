import Levi.BundleDensity
import Levi.BundleTrace
import Levi.BundleSign
import Levi.BundleCombine

/-!
# Descent and continuity of the curvature density

Under a change of homogeneous representative the scalar curvature has
weight |c|⁻², while the torsion has degree d. Both squared terms acquire
the same weight after multiplication by the metric coefficient. The
squared Euclidean weight in the density cancels it.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {v : Vec} {c : ℂ} {r : P → ℝ}

theorem beta_regular (F : Form d) (x : Vec) : ContDiffAt ℂ ∞ (beta F) x := by
  refine ContDiffAt.sum (f := fun i y =>
    F.A y i • (ContinuousLinearMap.proj i : Vec →L[ℝ] ℂ)) fun i _ => ?_
  have ha : AnalyticAt ℂ (fun y => F.A y i) x :=
    Levi.EntirePolynomial.analyticAt _ (F.entire i) (fun t y => F.hom t y i) x
  exact ha.contDiffAt.smul contDiffAt_const

theorem beta_hom (F : Form d) (c : ℂ) (v : Vec) :
    beta F (c • v) = c ^ (d+1) • beta F v := by
  ext1 w
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,beta_eval,F.hom,Finset.mul_sum,mul_assoc]

theorem dbeta_hom (F : Form d) (v : Vec) (hc : c ≠ 0) (u w : Vec) :
    dOne (beta F) (c • v) u w = c ^ d * dOne (beta F) v u w := by
  let T := c • ContinuousLinearMap.id ℂ Vec
  have h (x : Vec) := (beta_regular F x).differentiableAt (by simp)
  have he : beta F ∘ T = fun x => c ^ (d+1) • beta F x := funext (beta_hom F c)
  have he' := ((h (T v)).hasFDerivAt.comp v T.hasFDerivAt).fderiv
  rw [he,fderiv_const_smul (h v)] at he'
  have hd (s t : Vec) : fderiv ℝ (beta F) (c • v) s t =
      c ^ d * fderiv ℝ (beta F) v s t := by
    rw [((h _).hasFDerivAt.restrictScalars ℝ).fderiv,((h v).hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ (beta F) (T v) s t = c ^ d * fderiv ℂ (beta F) v s t
    have hst := DFunLike.congr_fun (DFunLike.congr_fun he' s) t
    rw [ContinuousLinearMap.comp_apply,show T s = c • s from rfl,map_smul] at hst
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul] at hst
    apply mul_left_cancel₀ hc
    rw [← hst,pow_succ]
    ring
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,hd,mul_sub]

theorem pot_reg (k : ℝ) (hv : v ≠ 0) (hr : SmoothScalarAt r (point v)) :
    ContDiffAt ℝ ∞ (potential k r) v := (model_smooth k hv).add (smooth_lift hv hr)

theorem pot_scale (k : ℝ) (hv : v ≠ 0) (hc : c ≠ 0)
    (hr : SmoothScalarAt r (point v)) :
    (∀ u, dc (potential k r) (c • v) (c • u) = dc (potential k r) v u) ∧
    (∀ u w, dOne (dc (potential k r)) (c • v) (c • u) (c • w) =
      dOne (dc (potential k r)) v u w) := by
  let T := c • ContinuousLinearMap.id ℂ Vec
  let L := potential k r
  have hL : ContDiffAt ℝ ∞ L (T v) :=
    pot_reg k (v := c • v) (smul_ne_zero hc hv) (by rwa [point_scale hv hc])
  have hs : L ∘ T =ᶠ[𝓝 v] fun y => L y - k * Real.log ‖c‖ := by
    filter_upwards [isOpen_ne.mem_nhds hv] with y hy
    change potential k r (c • y) = potential k r y - k * Real.log ‖c‖
    rw [potential,potential,point_scale hy hc,model,model,weight_smul,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)) (weight_pos hy).ne',Real.log_pow]
    push_cast
    ring
  have hp : pull T (dc L) =ᶠ[𝓝 v] dc L := by
    filter_upwards [hs.eventuallyEq_nhds,T.continuous.continuousAt.tendsto.eventually
      ((hL.of_le (m := 1) (by simp)).eventually (by simp))] with y hy hdy
    rw [← dc_pull T.differentiableAt (hdy.differentiableAt le_rfl),dc_germ hy]
    ext1 w
    rw [dc_apply,dc_apply,fderiv_sub_const]
  have hT : fderiv ℝ T v = T.restrictScalars ℝ := (T.hasFDerivAt.restrictScalars ℝ).fderiv
  have h₁ := hp.self_of_nhds
  rw [pull,hT] at h₁
  refine ⟨fun u => DFunLike.congr_fun h₁ u, fun u w => ?_⟩
  have h₂ := dOne_pull (f := T) (T.contDiff.contDiffAt.restrict_scalars ℝ)
    ((dc_smooth hL).differentiableAt (by simp)) u w
  rw [dOne_germ hp,hT] at h₂
  exact h₂.symm

private theorem dc_tangent {L : Vec → ℝ} (hL : ContDiffAt ℝ ∞ L v) (c : ℂ) (u w : Vec) :
    dOne (dc L) v (c • u) (c • w) = (↑(‖c‖^2) : ℂ) * dOne (dc L) v u w := by
  let A := dOne (dc L) v
  have hJ (s t : Vec) : A (Complex.I • s) (Complex.I • t) = A s t := by
    have hs := hL.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
    simp only [A,dOne_dc_eval hL,← mul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
      Complex.ofReal_neg,hs (Complex.I • t) s,hs (Complex.I • s) t]
    ring
  have hJ' : A (Complex.I • u) w = -A u (Complex.I • w) := by
    rw [← hJ u (Complex.I • w),← mul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
  have he (s : Vec) : c • s = c.re • s + c.im • (Complex.I • s) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • s) (Complex.re_add_im c).symm
  change A (c • u) (c • w) = _ * A u w
  rw [he u,he w,Complex.sq_norm,Complex.normSq_apply]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    hJ u w,hJ',Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem pot_exp_scale (d : ℕ) (r : P → ℝ) (hv : v ≠ 0) (hc : c ≠ 0) :
    (‖c‖^2)^(d+2) * Real.exp (2 * potential (twist d) r (c • v)) =
      Real.exp (2 * potential (twist d) r v) := by
  rw [potential_exp d r (smul_ne_zero hc hv),potential_exp d r hv,point_scale hv hc,
    weight_smul,mul_pow]
  have hn := norm_ne_zero_iff.mpr hc
  have hw := (weight_pos hv).ne'
  field_simp
  ring

theorem defect_hom (F : Form d) (hv : v ≠ 0) (hc : c ≠ 0)
    (hr : SmoothScalarAt r (point v)) (u w : Vec) :
    (↑(‖c‖^2) : ℂ) * defect F (potential (twist d) r) (c • v) u w =
      defect F (potential (twist d) r) v u w := by
  have hL := pot_reg (twist d) (v := c • v) (smul_ne_zero hc hv)
    (r := r) (by rwa [point_scale hv hc])
  have hd := (pot_scale (twist d) hv hc hr).2 u w
  rw [dc_tangent hL] at hd
  have hs := congrArg Complex.ofReal (pot_exp_scale d r hv hc)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hs
  have hz : c^(d+1) * conj (c^(d+1)) = ((‖c‖:ℂ)^2)^(d+1) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Complex.ofReal_pow,Complex.ofReal_pow]
    ring
  rw [defect,defect,mul_add,hd]
  congr 1
  rw [beta_hom,← hs]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,map_mul,Complex.ofReal_pow]
  rw [pow_succ ((‖c‖:ℂ)^2) (d+1),← hz]
  ring

theorem torsion_hom (F : Form d) (hv : v ≠ 0) (hc : c ≠ 0)
    (hr : SmoothScalarAt r (point v)) (u w : Vec) :
    torsion F (potential (twist d) r) (c • v) u w =
      c ^ d * torsion F (potential (twist d) r) v u w := by
  have hs (t : Vec) := (pot_scale (twist d) hv hc hr).1 t
  simp only [dc_smul] at hs
  simp only [torsion,dbeta_hom F v hc,beta_hom,ContinuousLinearMap.smul_apply,
    smul_eq_mul,pow_succ,← hs]
  ring

private theorem square_scale {H G : Vec → Vec → ℂ} {t : ℝ}
    (h : ∀ s z, (t:ℂ) * H s z = G s z) (u w : Vec) :
    t^2 * planeSquare H u w = planeSquare G u w := by
  simp only [planeSquare,← h,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.sub_re]
  ring

theorem densityAt_eq (F : Form d) {r : P → ℝ} {v : Vec}
    (hv : v ≠ 0) (hr : SmoothScalarAt r (point v)) :
    density F r (point v) = densityAt F (potential (twist d) r) v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [density,he,densityAt,densityAt,weight_smul,
    show (‖c‖ ^ 2 * weight v) ^ 2 / 2 = (weight v ^ 2 / 2) * (‖c‖ ^ 2)^2 by ring,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub,square_scale (defect_hom F hv hc hr),torsion_hom F hv hc hr,norm_mul,norm_pow,
    ← pot_exp_scale d r hv hc]
  ring

private theorem dOne_cont_at {a : One Vec} (ha : ContDiffAt ℝ ∞ a v) (u w : Vec) :
    ContinuousAt (fun x => dOne a x u w) v := by
  have hd (s t : Vec) : ContinuousAt (fun x => fderiv ℝ a x s t) v :=
    (((ha.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).continuousAt
  exact (hd u w).sub (hd w u)

theorem densityAt_continuousAt (F : Form d) {L : Vec → ℝ} (hL : ContDiffAt ℝ ∞ L v) :
    ContinuousAt (densityAt F L) v := by
  have hd := dc_smooth hL
  have hb := (beta_regular F v).restrict_scalars ℝ
  have hd' (u : Vec) : ContinuousAt (fun x => dc L x u) v :=
    (hd.clm_apply contDiffAt_const).continuousAt
  have hb' (u : Vec) : ContinuousAt (fun x => beta F x u) v :=
    (hb.clm_apply contDiffAt_const).continuousAt
  have hc' (u : Vec) : ContinuousAt (fun x => conj (beta F x u)) v :=
    Complex.continuous_conj.continuousAt.comp (hb' u)
  have he : ContinuousAt (fun x => Real.exp (2 * L x)) v :=
    (continuousAt_const.mul hL.continuousAt).rexp
  have he' : ContinuousAt (fun x => (Real.exp (2 * L x) : ℂ)) v :=
    Complex.continuous_ofReal.continuousAt.comp he
  have ht (u w : Vec) : ContinuousAt (fun x => torsion F L x u w) v :=
    ((dOne_cont_at hb u w).add ((hd' u).mul (hb' w))).sub ((hd' w).mul (hb' u))
  have h (u w : Vec) : ContinuousAt (fun x => defect F L x u w) v :=
    (dOne_cont_at hd u w).add ((he'.div_const 2).mul
      (((hb' u).mul (hc' w)).sub ((hb' w).mul (hc' u))))
  have hp (u w : Vec) : ContinuousAt (fun x => planeSquare (defect F L x) u w) v :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      ((((h u _).mul (h w _)).sub ((h u w).mul (h _ _))).add ((h u _).mul (h _ w))))
  let g (i j : Fin 3) (x : Vec) := planeSquare (defect F L x) (eps i) (eps j) -
      4 * Real.exp (2 * L x) * ‖torsion F L x (eps i) (eps j)‖ ^ 2
  have hg (i j : Fin 3) : ContinuousAt (g i j) v :=
    (hp _ _).sub ((continuousAt_const.mul he).mul ((ht _ _).norm.pow 2))
  have hsum (f : Fin 3 → Vec → ℝ) (hf : ∀ i, ContinuousAt (f i) v) :
      ContinuousAt (fun x => ∑ i, f i x) v :=
    tendsto_finset_sum (f := f) (a := fun i => f i v) _ (fun i _ => hf i)
  exact (((weight_smooth v).continuousAt.pow 2).div_const 2).mul
    (hsum (fun i x => ∑ j, g i j x) fun i => hsum (g i) (hg i))

theorem density_continuousOn {K : Set P} {d : ℕ} (F : Form d) {r : P → ℝ}
    (hc : IsClosed K) (hr : ∀ x ∈ Kᶜ, SmoothScalarAt r x) :
    ContinuousOn (density F r) Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply descend_cont
  intro v hv he
  subst x
  apply (densityAt_continuousAt F (pot_reg (twist d) hv (hr _ hx))).congr
  filter_upwards [isOpen_ne.mem_nhds hv,
    (continuousAt_point hv).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with w hw hw'
  exact (densityAt_eq F hw (hr _ hw')).symm

end Levi.CP2.Bundle
