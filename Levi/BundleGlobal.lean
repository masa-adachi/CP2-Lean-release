import Levi.BundleBasic
import Levi.BundleStokes
import Levi.BundleGlued
import Levi.BundleSquare
import Levi.BundleGauge
import Levi.BundlePairing
import Levi.FSMass

/-! # Stokes on projective space and the integral in (6.5) -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {a b : One Vec}

private theorem split_top (w : Fin 3 → P → ℝ) (hw : ∀ x, ∑ i, w i x = 1)
    (ha : ∀ i, SmoothOff ∅ (fun v => w i (point v) • a v)) (b : One Vec)
    (m : Fin 3) (z : PlanePair) :
    topPair (chartForm a m) (chartForm b m) z =
      ∑ i, topPair (chartForm (fun v => w i (point v) • a v) m) (chartForm b m) z := by
  let f := fun i => chartForm (fun v => w i (point v) • a v) m
  have hs : chartForm a m = fun y => ∑ i, f i y := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    simp only [f,chartForm,pull,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,← Finset.sum_smul,hw,one_smul]
  have hd (i : Fin 3) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (f i) z :=
    (chartForm_smooth (ha i) m).differentiable (by simp) z
  have he (u v : PlanePair) : dOne (chartForm a m) z u v = ∑ i, dOne (f i) z u v := by
    rw [hs]
    simp only [dOne,fderiv_sum hd,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.sum_apply,Finset.sum_sub_distrib]
  change _ = ∑ i, topPair (f i) (chartForm b m) z
  simp only [topPair,top,wedge,he,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Complex.re_sum,Finset.sum_neg_distrib]

theorem global_stokes (ha : Basic a) (hb : SmoothOff ∅ b) (cb : Compatible b)
    {g : P → ℝ} (hg : Glued a b g) : (∫ x, g x ∂fs) = 0 := by
  let U := fun i : Fin 3 => (chart i).source
  have hcov : (univ : Set P) ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (chart_cover x)
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ)
    isClosed_univ U (fun i => (chart i).open_source) hcov
  let f := fun i (v : Vec) => w i (point v) • a v
  have h₁ (i : Fin 3) : Basic (f i) :=
    ha.smul (f := (w i : P → ℝ)) fun _ hv => smooth_lift hv ((w i).contMDiff _)
  choose G hc hG using fun i => glued_exists (h₁ i).1 hb (h₁ i).compatible cb
  have hi (i : Fin 3) : (∫ x, G i x ∂fs) = 0 := by
    have hs : HasCompactSupport (chartForm (f i) i) := by
      apply (affine_compact i (f := (w i : P → ℝ)) (hw i)).mono
      intro y hy h0
      apply hy
      have hz : w i (point (rep i y)) = 0 := by rwa [point_eq (rep_ne _ _)]
      apply ContinuousLinearMap.ext
      intro u
      simp [chartForm,pull,f,hz,Complex.real_smul]
    rw [affine_integral i (hc i)]
    simp_rw [← hG i i]
    exact affine_stokes (chartForm_smooth (h₁ i).1 i) (chartForm_smooth hb i) hs
  have he : g = fun x => ∑ i, G i x := by
    funext x
    obtain ⟨m,hm⟩ := chart_cover x
    have hw' (y : P) := (finsum_eq_sum_of_fintype (fun i => w i y)).symm.trans
      (w.sum_eq_one (mem_univ y))
    have h := split_top (fun i => w i) hw' (fun i => (h₁ i).1) b m (chart m x)
    change topPair _ _ _ = ∑ i, topPair (chartForm (f i) m) (chartForm b m) (chart m x) at h
    unfold Glued at hg hG
    simp only [hg,hG,(chart m).left_inv hm,← Finset.mul_sum] at h
    exact mul_left_cancel₀ (chartDensity_pos _).ne' h
  rw [he,integral_finset_sum Finset.univ (fun i _ =>
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_eq_zero fun i _ => hi i

theorem chern_square (k : ℝ) (ha : Basic a) :
    ∃ g : P → ℝ, Continuous g ∧ Glued (canonical k - a) (canonical k - a) g ∧
      (∫ x, g x ∂fs) = 4 * Real.pi^2 * k^2 := by
  have hs := canonical_smooth k
  have hc := canonical_compatible k
  have ht := smooth_sub hs ha.1
  have hb := compatible_sub hs ha.1 hc ha.compatible
  obtain ⟨q,hq,gq⟩ := glued_exists ha.1 hs ha.compatible hc
  obtain ⟨r,hr,gr⟩ := glued_exists ha.1 ht ha.compatible hb
  have gp : Glued (canonical k) (canonical k) (fun _ => 2 * (2*k)^2) := by
    intro i z
    exact (canonical_square k i z).trans (mul_comm _ _)
  refine ⟨_,(continuous_const.sub hq).sub hr,glued_sub_square hs ha.1 gp gq gr,?_⟩
  have iq := hq.integrable_of_hasCompactSupport (μ := fs) (HasCompactSupport.of_compactSpace _)
  have ir := hr.integrable_of_hasCompactSupport (μ := fs) (HasCompactSupport.of_compactSpace _)
  have ip : Integrable (fun _ : P => 2 * (2*k)^2) fs := integrable_const _
  have ipq : Integrable (fun x => 2 * (2*k)^2 - q x) fs := ip.sub iq
  rw [integral_sub ipq ir,integral_sub ip iq,global_stokes ha hs hc gq,
    global_stokes ha ht hb gr,integral_const,fs_volume,smul_eq_mul]
  ring

end Levi.CP2.Bundle
