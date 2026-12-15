import Levi.BundleContinuity

/-!
# Radial components on the punctured cone

Differentiating the scalar action on a covector gives its exterior
derivative in the radial direction when the radial component is locally
constant. For the form β this yields the degree d + 2, cancelling the
radial logarithmic derivative of the metric.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff

variable {d : ℕ} {v : Vec} {r : P → ℝ}

private theorem radial_formula {a : One Vec}
    (hd : DifferentiableAt ℝ a v) (c : ℂ) (w : Vec)
    (hr : (fun y => a y (c • y)) =ᶠ[𝓝 v] fun _ => a v (c • v)) :
    dOne a v (c • v) w = fderiv ℝ (fun z : ℂ => a (z • v) (z • w)) 1 c := by
  let S := c • ContinuousLinearMap.id ℝ Vec
  let V := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  let W := (ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ
  have h₁ : a v (c • w) + fderiv ℝ a v w (c • v) = 0 := by
    have h := hd.hasFDerivAt.clm_apply (S.hasFDerivAt (x := v))
    exact DFunLike.congr_fun (h.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (a v (c • v)) v).congr_of_eventuallyEq hr)) w
  have hv : V 1 = v := one_smul ℂ v
  have hw : W 1 = w := one_smul ℂ w
  have hda : DifferentiableAt ℝ a (V 1) := by rwa [hv]
  have h := ((hda.hasFDerivAt.comp 1 V.hasFDerivAt).clm_apply W.hasFDerivAt).fderiv
  change dOne a v (c • v) w = fderiv ℝ (fun z => a (V z) (W z)) 1 c
  simp only [Function.comp_apply] at h
  rw [h,hv,hw]
  change fderiv ℝ a v (c • v) w - fderiv ℝ a v w (c • v) =
    a v (c • w) + fderiv ℝ a v (c • v) w
  rw [eq_neg_of_add_eq_zero_left h₁]
  ring

theorem dOne_radial {K : Set P} {a : One Vec} {v : Vec} (hc : IsClosed K)
    (ha : Equivariant K a) (hs : SmoothOff K a)
    (hr : ∀ y : Vec, y ≠ 0 → point y ∈ Kᶜ → ∀ c : ℂ, a y (c • y) = a v (c • v))
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) (c : ℂ) (w : Vec) :
    dOne a v (c • v) w = 0 := by
  have h : (fun y => a y (c • y)) =ᶠ[𝓝 v] fun _ => a v (c • v) := by
    filter_upwards [isOpen_ne.mem_nhds hv,
      (continuousAt_point hv).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with y hy hy'
    exact hr y hy hy' c
  have he : (fun z : ℂ => a (z • v) (z • w)) =ᶠ[𝓝 1] fun _ => a v w := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    exact ha v hv hx z hz w
  rw [radial_formula ((hs v hv hx).differentiableAt (by simp)) c w h,
    he.fderiv_eq,fderiv_const]
  rfl

theorem potential_radial {v : Vec} {r : P → ℝ} (k : ℝ)
    (hv : v ≠ 0) (hr : SmoothScalarAt r (point v)) (c : ℂ) :
    dc (potential k r) v (c • v) = -(k:ℂ) * c := by
  let V := ContinuousLinearMap.toSpanSingleton ℂ v
  have hV : V 1 = v := one_smul ℂ v
  have hd : DifferentiableAt ℝ (potential k r) (V 1) := by
    rw [hV]
    exact (pot_reg k hv hr).differentiableAt (by simp)
  have h := dc_pull V.differentiableAt hd
  rw [pull,(V.hasFDerivAt.restrictScalars ℝ).fderiv,hV] at h
  have he : potential k r ∘ V =ᶠ[𝓝 1] fun z => potential k r v - k * Real.log ‖z‖ := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    change potential k r (z • v) = potential k r v - k * Real.log ‖z‖
    rw [potential,potential,point_scale hv hz,model,model,weight_smul,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) (weight_pos hv).ne',Real.log_pow]
    push_cast
    ring
  rw [dc_germ he] at h
  have hg : DifferentiableAt ℝ (fun z : ℂ => Real.log ‖z‖) 1 :=
    ((differentiableAt_id' (𝕜 := ℝ)).norm ℂ one_ne_zero).log (by simp)
  have hl : dc (fun z : ℂ => Real.log ‖z‖) 1 c = c := by
    rw [dc_log_norm (f := fun z : ℂ => z) differentiableAt_id' one_ne_zero]
    simp
  rw [dc_apply] at hl
  simp only [smul_eq_mul] at hl
  refine (DFunLike.congr_fun h.symm c).trans ?_
  rw [dc_apply,fderiv_const_sub,fderiv_const_mul hg]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Complex.ofReal_neg,Complex.ofReal_mul]
  conv_rhs => rw [← hl]
  ring

theorem beta_radial (F : Form d) (v : Vec) (c : ℂ) : beta F v (c • v) = 0 := by
  rw [beta_smul,beta_eval,F.radial,mul_zero]

theorem torsion_radial (F : Form d) (hv : v ≠ 0) (hr : SmoothScalarAt r (point v))
    (c : ℂ) (w : Vec) : torsion F (potential (twist d) r) v (c • v) w = 0 := by
  have hr' : (fun y => beta F y (c • y)) =ᶠ[𝓝 v] fun _ => beta F v (c • v) :=
    Eventually.of_forall fun y => (beta_radial F y c).trans (beta_radial F v c).symm
  have he : (fun z : ℂ => beta F (z • v) (z • w)) = fun z => z ^ (d+2) * beta F v w := by
    funext z
    rw [beta_hom,ContinuousLinearMap.smul_apply,beta_smul,smul_eq_mul,pow_succ z (d+1),mul_assoc]
  have hd := (((hasDerivAt_id' (1:ℂ)).pow (d+2)).mul_const (beta F v w)).hasFDerivAt
  rw [torsion,radial_formula (((beta_regular F v).restrict_scalars ℝ).differentiableAt
    (by simp)) c w hr',he,(hd.restrictScalars ℝ).fderiv,potential_radial _ hv hr,beta_radial]
  change c * (↑(d+2 : ℕ) * (1:ℂ) ^ (d+2-1) * 1 * beta F v w) + _ - _ = 0
  simp only [twist,one_pow]
  push_cast
  ring

end Levi.CP2.Bundle
