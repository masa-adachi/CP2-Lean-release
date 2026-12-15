import Levi.PencilLaplacian
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Critical values of harmonic heights

The complex derivative is holomorphic. Near every critical point it
either vanishes identically or has an isolated zero. In either case all
nearby critical points have the same height. Second countability then
gives a countable set of critical values, even for disconnected collars.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex Levi.Transverse
open scoped ContDiff

variable {U : Set ℂ} {f : ℂ → ℝ} {x : ℂ}

private theorem dz_zero_iff (hs : DifferentiableAt ℝ f x) :
    dz (fun z => (f z : ℂ)) x = 0 ↔ fderiv ℝ f x = 0 := by
  have he (v : ℂ) : fderiv ℝ (fun z => (f z : ℂ)) x v = (fderiv ℝ f x v : ℂ) :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp x hs.hasFDerivAt).fderiv v
  rw [dz,he,he]
  constructor
  · intro h
    have h0 := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
    have h1 : fderiv ℝ f x 1 = 0 := by simpa using congrArg Complex.re h0
    have hi : fderiv ℝ f x I = 0 := by simpa using (congrArg Complex.im h0).symm
    apply ContinuousLinearMap.ext
    intro v
    have hv : fderiv ℝ f x v = v.re • fderiv ℝ f x 1 + v.im • fderiv ℝ f x I := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp [real_smul]
    rw [hv,h1,hi]
    simp
  · intro h
    simp [h]

private theorem harmonic_dz_analytic (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (hl : ∀ z ∈ U, planarLap f z = 0)
    (hx : x ∈ U) : AnalyticAt ℂ (dz (fun z => (f z : ℂ))) x := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ho.mem_nhds hx] with z hz
  apply hol_of_dbar_zero
  · have hd : ContDiffAt ℝ ∞ (fun w => (f w : ℂ)) z :=
      ofRealCLM.contDiff.contDiffAt.comp z (hs z hz)
    have he := (hd.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl
    simpa only [dz, div_eq_mul_inv] using ((he.clm_apply (differentiableAt_const 1)).sub
      ((he.clm_apply (differentiableAt_const I)).const_mul I)).mul_const ((2:ℂ)⁻¹)
  · rw [dbar_dz_real ((hs z hz).of_le (by exact WithTop.coe_le_coe.mpr le_top)),hl z hz]
    simp

private theorem critical_local (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (hl : ∀ z ∈ U, planarLap f z = 0)
    (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, fderiv ℝ f z = 0 → f z = f x := by
  rcases (harmonic_dz_analytic ho hs hl hx).eventually_eq_zero_or_eventually_ne_zero
    with h | h
  · obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) h)
    have hd (z) (hz : z ∈ ball x r) :=
      (hs z (hr' hz).1).differentiableAt (by simp)
    have h0 (z) (hz : z ∈ ball x r) : fderivWithin ℝ f (ball x r) z = 0 := by
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      exact (dz_zero_iff (hd z hz)).mp (hr' hz).2
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact fun _ => (convex_ball x r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hd z hz).differentiableWithinAt) h0 hy (mem_ball_self hr)
  · filter_upwards [eventually_nhdsWithin_iff.mp h,ho.mem_nhds hx] with y hy hu
    intro he
    by_cases hxy : y = x
    · rw [hxy]
    exact (hy hxy ((dz_zero_iff ((hs y hu).differentiableAt (by simp))).mpr he)).elim

/-- Critical values of a smooth harmonic function form a countable set. -/
theorem countable_critical_height (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (hl : ∀ z ∈ U, planarLap f z = 0) :
    (f '' {z | z ∈ U ∧ fderiv ℝ f z = 0}).Countable := by
  let S := {z | z ∈ U ∧ fderiv ℝ f z = 0}
  have he (x) (hx : x ∈ S) : {y | f y = f x} ∈ 𝓝[S] x := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [critical_local ho hs hl hx.1] with y hy
    exact fun h => hy h.2
  obtain ⟨T,_,ht,hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin he
  apply (ht.image f).mono
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,heq⟩ := mem_iUnion₂.mp (hcover hz)
  exact ⟨w,hw,Eq.symm heq⟩

end Levi.ConePencil
