import Levi.ConeCharts
import Levi.ConeScaling
import Levi.ConeSmooth

/-!
# Laplacian of homogeneous polynomial weights on the cone

Multiplication by the squared Euclidean length contributes its trace 12
and four times the real radial derivative. For an expression of degree
2m the radial derivative is 2m times the original expression. Iterating
this identity gives the formula for any positive integer weight exponent.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff RealInnerProductSpace

private theorem planar_product {h k : ℂ → ℝ} {x : ℂ}
    (hh : ContDiffAt ℝ ∞ h x) (hk : ContDiffAt ℝ ∞ k x) :
    planarLap (fun z => h z * k z) x = h x * planarLap k x +
      2 * (fderiv ℝ h x 1 * fderiv ℝ k x 1 +
           fderiv ℝ h x Complex.I * fderiv ℝ k x Complex.I) + k x * planarLap h x := by
  have hd (a : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun w => h w * k w) z a) x a =
      h x * fderiv ℝ (fun z => fderiv ℝ k z a) x a +
      2 * (fderiv ℝ h x a * fderiv ℝ k x a) +
      k x * fderiv ℝ (fun z => fderiv ℝ h z a) x a := by
    have hv {g : ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g x) :
        DifferentiableAt ℝ (fun z => fderiv ℝ g z a) x :=
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have he : (fun z => fderiv ℝ (fun w => h w * k w) z a) =ᶠ[𝓝 x]
        fun z => h z * fderiv ℝ k z a + k z * fderiv ℝ h z a := by
      filter_upwards [(hh.of_le (m := 1) (by simp)).eventually (by simp),
        (hk.of_le (m := 1) (by simp)).eventually (by simp)] with z hz kz
      rw [fderiv_mul (hz.differentiableAt le_rfl) (kz.differentiableAt le_rfl)]
      rfl
    have ah := hh.differentiableAt (by simp)
    have ak := hk.differentiableAt (by simp)
    rw [he.fderiv_eq, fderiv_add (ah.mul (hv hk)) (ak.mul (hv hh)),
      fderiv_mul ah (hv hk), fderiv_mul ak (hv hh)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  unfold planarLap
  rw [hd,hd]
  ring

private theorem axis_value (v : Vec) (j : Fin 3) (z : ℂ) :
    weight (axis v j z) = weight v - ‖v j‖^2 + ‖v j + z‖^2 := by
  fin_cases j <;> simp [weight,axis,Fin.sum_univ_three,Pi.single_apply] <;> ring

private theorem axis_diff (v : Vec) (j : Fin 3) (z a : ℂ) :
    fderiv ℝ (weight ∘ axis v j) z a = 2 * ⟪v j + z,a⟫ := by
  have hh : HasFDerivAt (fun w => v j + w) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_add _
  simp only [Function.comp_def,axis_value]
  rw [(hh.norm_sq.const_add (weight v - ‖v j‖^2)).fderiv]
  simp [two_smul,two_mul]
  ring

private theorem axis_lap (v : Vec) (j : Fin 3) :
    planarLap (weight ∘ axis v j) 0 = 4 := by
  have hs (a : ℂ) :
      fderiv ℝ (fun z => fderiv ℝ (weight ∘ axis v j) z a) 0 a = 2 * ‖a‖^2 := by
    simp_rw [axis_diff]
    have hh : HasFDerivAt (fun w => v j + w) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) 0).const_add _
    rw [((hh.inner ℝ (hasFDerivAt_const a 0)).const_mul 2).fderiv]
    simp [fderivInnerCLM_apply,real_inner_self_eq_norm_sq,two_smul,two_mul]
  rw [planarLap,hs,hs]
  norm_num

private theorem mixed_axis_value (v : Vec) (j : Fin 3) (L : ℂ →L[ℝ] ℝ) :
    2 * (fderiv ℝ (weight ∘ axis v j) 0 1 * L 1 +
      fderiv ℝ (weight ∘ axis v j) 0 Complex.I * L Complex.I) = 4 * L (v j) := by
  have hr : ⟪v j,(1:ℂ)⟫ = (v j).re := by
    change ((1:ℂ) * (starRingEnd ℂ) (v j)).re = _
    simp
  have hi : ⟪v j,Complex.I⟫ = (v j).im := by
    change (Complex.I * (starRingEnd ℂ) (v j)).re = _
    simp
  have he : L (v j) = L ((v j).re • (1:ℂ) + (v j).im • Complex.I) := by
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  rw [axis_diff,axis_diff,add_zero,hr,hi,he,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

private def coneTrace (q : Vec → ℝ) (v : Vec) :=
  ∑ j : Fin 3, planarLap (q ∘ axis v j) 0

private theorem trace_weight_mul {q : Vec → ℝ} {v : Vec}
    (hq : ContDiffAt ℝ ∞ q v) :
    coneTrace (fun w => weight w * q w) v =
      weight v * coneTrace q v + 4 * fderiv ℝ q v v + 12 * q v := by
  have hs (j : Fin 3) :
      planarLap ((fun w => weight w * q w) ∘ axis v j) 0 =
        weight v * planarLap (q ∘ axis v j) 0 +
        4 * fderiv ℝ q v (v j • (Pi.single j 1 : Vec)) + q v * 4 := by
    have hw : ContDiffAt ℝ ∞ (weight ∘ axis v j) 0 :=
      (weight_smooth _).comp 0 ((axis_analytic v j _).contDiffAt.restrict_scalars ℝ)
    have hq' : ContDiffAt ℝ ∞ q (axis v j 0) := by rwa [axis_zero]
    have ht := hq'.comp (f := axis v j) 0 ((axis_analytic v j _).contDiffAt.restrict_scalars ℝ)
    have he : fderiv ℝ (q ∘ axis v j) 0 (v j) =
        fderiv ℝ q (axis v j 0) (v j • (Pi.single j 1 : Vec)) :=
      DFunLike.congr_fun ((hq'.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((axis_deriv v j 0).hasFDerivAt.restrictScalars ℝ)).fderiv (v j)
    have hp := planar_product hw ht
    rw [mixed_axis_value,he,axis_lap,Function.comp_apply,Function.comp_apply,axis_zero] at hp
    exact hp
  have hv : ∑ j, v j • (Pi.single j 1 : Vec) = v := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  unfold coneTrace
  simp only [hs,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,hv,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private def weightedLift (f : P → ℝ) (n : ℕ) (w : Vec) := weight w ^ n * f (point w)

private theorem weighted_radial {v : Vec} (hv : v ≠ 0) {f : P → ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ ∞ (weightedLift f n) v) :
    fderiv ℝ (weightedLift f n) v v = 2 * (n : ℝ) * weightedLift f n v := by
  have hd : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const v
  have he : weightedLift f n ∘ (fun t : ℝ => t • v) =ᶠ[𝓝 1]
      fun t : ℝ => t ^ (2*n) * weightedLift f n v := by
    filter_upwards [continuousAt_id.eventually_ne (show id (1 : ℝ) ≠ 0 from one_ne_zero)]
      with t ht
    have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have ht' : t • v = (t : ℂ) • v := by
      funext j
      simp [Complex.real_smul]
    have hp : point ((t : ℂ) • v) = point v := by
      rw [point_eq (smul_ne_zero hc hv),point_eq hv]
      exact ((mk_eq_iff hv (smul_ne_zero hc hv)).mpr ⟨_,hc,rfl⟩).symm
    rw [Function.comp_apply,ht',weightedLift,weightedLift,hp,weight_smul,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,mul_pow,pow_mul,mul_assoc]
  have hs : HasDerivAt (fun t : ℝ => t ^ (2*n) * weightedLift f n v)
      (2 * (n : ℝ) * weightedLift f n v) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).pow (2*n)).mul_const (weightedLift f n v)
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd
    (one_smul ℝ _).symm).unique (hs.congr_of_eventuallyEq he)

private theorem trace_step {v : Vec} (hv : v ≠ 0) {f : P → ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ ∞ (f ∘ point) v) :
    coneTrace (weightedLift f (n+1)) v =
      weight v * coneTrace (weightedLift f n) v +
        (8 * (n : ℝ) + 12) * weight v ^ n * f (point v) := by
  have hs : ContDiffAt ℝ ∞ (weightedLift f n) v := ((weight_smooth v).pow n).mul hf
  have he : weightedLift f (n+1) = fun w => weight w * weightedLift f n w := by
    funext w
    rw [weightedLift,weightedLift,pow_succ',mul_assoc]
  rw [he,trace_weight_mul hs,weighted_radial hv n hs]
  unfold weightedLift
  ring

theorem radial_trace (n : ℕ) {v : Vec} (hv : v ≠ 0) {f : P → ℝ}
    (hf : ∀ x, SmoothScalarAt f x) :
    (∑ j : Fin 3, planarLap (fun z => weight (axis v j z) ^ (n+1) *
      f (point (axis v j z))) 0) =
    weight v ^ n * (lap f (point v) + 4 * ((n:ℝ)+1) * ((n:ℝ)+3) * f (point v)) := by
  have hs := smooth_lift hv (hf (point v))
  change coneTrace (weightedLift f (n+1)) v = _
  induction n with
  | zero =>
    have h₀ : weightedLift f 0 = f ∘ point := by
      funext w
      simp [weightedLift]
    have hL : weight v * coneTrace (f ∘ point) v = lap f (point v) :=
      (lapAt_eq f hv (hs.of_le (by exact WithTop.coe_le_coe.mpr le_top))).symm
    rw [trace_step hv 0 hs,h₀,hL]
    norm_num
  | succ n ih =>
    rw [trace_step hv (n+1) hs,ih,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end Levi.CP2.ConeMetric
