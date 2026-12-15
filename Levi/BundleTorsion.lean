import Levi.BundleGauge
import Levi.BundleDensity
import Levi.BundleStar

/-!
# Torsion in a transverse holomorphic frame

The same holomorphic multiplier expresses both the transverse differential
as a multiple of β and the change of logarithmic potential. Its logarithmic
derivative cancels the exterior derivative of β in the torsion.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {v : Vec}

private theorem frame_deriv {t : P → ℂ} {c : ℂ}
    (ht : AnalyticAt ℂ (t ∘ point) v)
    (hd : ∀ k, deriv (line t v k) 0 = c * F.A v k) :
    fderiv ℝ (t ∘ point) v = c • beta F v := by
  have he (k : Fin 3) : fderiv ℂ (t ∘ point) v (eps k) = c * F.A v k := by
    rw [← hd]
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (axis_deriv v k 0) (by simp)).deriv.symm
  ext1 w
  rw [(ht.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ (t ∘ point) v w = c * beta F v w
  have hw : w = ∑ k, w k • eps k := by
    funext l
    simp [Finset.sum_apply,eps,Pi.single_apply]
  rw [beta_eval]
  conv_lhs => rw [hw,map_sum]
  simp only [map_smul,he,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The logarithm and the derivative use a single holomorphic multiplier. -/
theorem transverse_frame (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    ∃ g : Vec → ℂ, AnalyticAt ℂ g v ∧ g v ≠ 0 ∧
      fderiv ℝ (B.t i ∘ point) =ᶠ[𝓝 v] (fun w => g w • beta F w) ∧
      ((background h).b i ∘ point) =ᶠ[𝓝 v]
        (fun w => model (twist d) w - Real.log ‖g w‖) := by
  have ht := analytic_t h hv hi
  obtain ⟨g,hg,hn,he⟩ := frame_germ h hv hi ht
  refine ⟨g,hg,hn,?_,?_⟩
  · filter_upwards [ht.eventually_analyticAt,he] with w hw hd
    exact frame_deriv hw hd
  have hp : F.A v ≠ 0 := (h.regular v hv).mp ⟨i,by rwa [← point_eq hv]⟩
  have hc : Continuous F.A := continuous_pi (fun k => (F.entire k).continuous)
  filter_upwards [he,ht.eventually_analyticAt,hg.continuousAt.eventually_ne hn,
    continuousAt_id.eventually_ne (show id v ≠ 0 from hv),hc.continuousAt.eventually_ne hp]
    with w hd htw hw hw' hfw
  change w ≠ 0 at hw'
  have h₁ := (weight_pos hw').ne'
  have h₂ := (weight_pos hfw).ne'
  have h₃ := norm_ne_zero_iff.mpr hw
  change logFrame F (B.t i) (point w) = _
  rw [logFrame,massAt_eq F hw',transSq_eq _ hw' htw,transSq_of_frame hd,massAt,
    Real.log_div h₂ (pow_ne_zero _ h₁),Real.log_mul h₁ (mul_ne_zero (pow_ne_zero _ h₃) h₂),
    Real.log_mul (pow_ne_zero _ h₃) h₂,Real.log_pow,Real.log_pow,model,twist]
  push_cast
  ring

theorem dOne_beta_frame {t g : Vec → ℂ}
    (ht : AnalyticAt ℂ t v) (hg : AnalyticAt ℂ g v) (hn : g v ≠ 0)
    (he : fderiv ℝ t =ᶠ[𝓝 v] (fun w => g w • beta F w)) (a b : Vec) :
    dOne (beta F) v a b = -dc (fun w => Real.log ‖g w‖) v a * beta F v b +
      dc (fun w => Real.log ‖g w‖) v b * beta F v a := by
  have hβ : beta F =ᶠ[𝓝 v] fun w => (g w)⁻¹ • fderiv ℝ t w := by
    filter_upwards [he,hg.continuousAt.eventually_ne hn] with w hw hn'
    rw [hw,inv_smul_smul₀ hn']
  have hr : ContDiffAt ℝ 2 t v := ht.contDiffAt.restrict_scalars ℝ
  have hdf := (hr.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hcf := hg.differentiableAt.hasFDerivAt
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt v hcf).restrictScalars ℝ
  simp only [Function.comp_def] at hi
  rw [dOne_germ hβ,dOne,(hi.smul hdf.hasFDerivAt).fderiv,dc_log_norm hg.differentiableAt hn]
  have hs (A : Vec →L[ℂ] ℂ) (w : Vec) : A.restrictScalars ℝ w = A w := rfl
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    (hcf.restrictScalars ℝ).fderiv,he.eq_of_nhds,hs,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [hr.isSymmSndFDerivAt (by simp) a b]
  field_simp
  ring

theorem torsion_at (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∑ l, χ l (point v) = 1) (a b : Vec) :
    torsion F (potential (twist d) (fun x => (background h).offset K j χ x + u x)) v a b =
      liftedEta h K j χ u v a * beta F v b - liftedEta h K j χ u v b * beta F v a := by
  obtain ⟨g,hg,hn,ht,hl⟩ := transverse_frame h hv hi
  obtain ⟨c,hc⟩ := star_point h hk A hu hv hi hx hs
  let q := adapted h K j χ u i ∘ point
  let L := potential (twist d) (fun x => (background h).offset K j χ x + u x)
  have he : L =ᶠ[𝓝 v] (fun w => q w + Real.log ‖g w‖) := by
    filter_upwards [hl] with w hw
    change (background h).b i (point w) = _ at hw
    simp only [L,potential,q,Function.comp_apply,adapted,hw]
    ring
  have hq : DifferentiableAt ℝ q v :=
    (smooth_lift hv (adapted_smooth h hk A hu hi hx)).differentiableAt (by simp)
  have hlog : ContDiffAt ℝ ∞ (fun w => Real.log ‖g w‖) v :=
    ((hg.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hcov (w : Vec) : dc L v w = liftedEta h K j χ u v w + c * beta F v w +
      dc (fun w => Real.log ‖g w‖) v w := by
    have hv' : dc q v w - liftedEta h K j χ u v w = c * beta F v w := hc w
    rw [dc_germ he,dc_add hq (hlog.differentiableAt (by simp)),ContinuousLinearMap.add_apply,← hv']
    ring
  change torsion F L v a b = _
  rw [torsion,dOne_beta_frame (analytic_t h hv hi) hg hn ht,hcov,hcov]
  ring

theorem torsion_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, ∀ v : Vec, v ≠ 0 → point v = y → ∀ a b : Vec,
      torsion F (potential (twist d) (fun x => (background h).offset K j χ x + u x)) v a b =
        liftedEta h K j χ u v a * beta F v b - liftedEta h K j χ u v b * beta F v a := by
  apply eventually_inf_principal.mpr
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  filter_upwards [eventually_nhdsSet_iff_forall.mp A.sum x hx,(B.e i).open_source.eventually_mem hi]
    with y hs hy hy' v hv he
  subst y
  exact torsion_at h hk A hu hv hy hy' hs

end Levi.CP2.Bundle
