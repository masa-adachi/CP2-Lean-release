import Levi.JBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local real polar coordinates along a complex trajectory

The prescribed angle may be any real lift of the initial direction.
Taking the logarithm after division by the initial value places its
argument at one, so no restriction on the branch of this angle is needed.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Filter Topology

private theorem rotate_ratio {r : ℝ} (hr : 0 < r) (a β θ : ℝ) :
    polar a (β+θ) / polar r θ = polar (a/r) β := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h := Complex.exp_ne_zero ((θ : ℂ) * Complex.I)
  simp only [polar,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_div]
  field_simp
  ring

private theorem exp_rotate (r θ : ℝ) (z : ℂ) :
    polar r θ * Complex.exp z = polar (r * Real.exp z.re) (θ + z.im) := by
  simp only [polar,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_add,add_mul,
    Complex.exp_add]
  conv_lhs =>
    arg 2
    rw [← Complex.re_add_im z, Complex.exp_add]
  ring

/-- Local radial and angular velocities of a real-parameter curve.
The radius coefficient of the velocity is allowed to have either sign. -/
theorem hasDeriv_polar {v : ℝ → ℂ} {r θ a β : ℝ} (hr : 0 < r)
    (hv : v 0 = polar r θ) (hd : HasDerivAt v (polar a (β+θ)) 0) :
    ∃ R T : ℝ → ℝ, R 0 = r ∧ T 0 = θ ∧ HasDerivAt R (a * Real.cos β) 0 ∧
      HasDerivAt T (a/r * Real.sin β) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), v t = polar (R t) (T t)) := by
  have hn : v 0 ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  let u := fun t => v t / v 0
  have h0 : u 0 = 1 := div_self hn
  have hu : HasDerivAt u (polar (a/r) β) 0 := by
    have h := hd.div_const (v 0)
    have he : polar a (β+θ) / v 0 = polar (a/r) β := by rw [hv,rotate_ratio hr]
    rwa [he] at h
  let L := fun t => Complex.log (u t)
  have hl0 : L 0 = 0 := by simp only [L,h0,Complex.log_one]
  have hl : HasDerivAt L (polar (a/r) β) 0 := by
    have h := hu.clog_real (by rw [h0]; exact Complex.one_mem_slitPlane)
    rwa [h0,div_one] at h
  have hre : HasDerivAt (fun t => (L t).re) (a/r * Real.cos β) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hl
    have he : Complex.reCLM (polar (a/r) β) = a/r * Real.cos β := by
      simp only [Complex.reCLM_apply,polar,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
    rwa [he] at h
  have him : HasDerivAt (fun t => (L t).im) (a/r * Real.sin β) 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hl
    have he : Complex.imCLM (polar (a/r) β) = a/r * Real.sin β := by
      simp only [Complex.imCLM_apply,polar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im,zero_mul,add_zero]
    rwa [he] at h
  refine ⟨fun t => r * Real.exp (L t).re, fun t => θ + (L t).im, ?_, ?_, ?_, him.const_add θ, ?_⟩
  · simp [hl0]
  · simp [hl0]
  · have h := hre.exp.const_mul r
    rw [hl0,Complex.zero_re,Real.exp_zero,one_mul] at h
    convert h using 1
    field_simp
  · filter_upwards [hu.continuousAt.eventually_ne (h0 ▸ one_ne_zero : u 0 ≠ 0)] with t ht
    rw [← exp_rotate,← hv,show L t = Complex.log (u t) from rfl,Complex.exp_log ht]
    exact (mul_div_cancel₀ (v t) hn).symm

/-- Rotate the complex velocity by the median phase, then restrict the
resulting tangent curve to real time and lift its three arguments. -/
theorem Trapped.polar_arc {S : Set Vec} {d : ℕ} (hs : Trapped d S) {r θ : Tri}
    (hr : ∀ i, 0 < r i) (hv : vec r θ ∈ S) :
    ∃ R T : ℝ → Tri, R 0 = r ∧ T 0 = θ ∧
      (∀ i, HasDerivAt (fun t => R t i) (r (i+1)^d * Real.cos (beta d θ i)) 0) ∧
      (∀ i, HasDerivAt (fun t => T t i) (r (i+1)^d / r i * Real.sin (beta d θ i)) 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), vec (R t) (T t) ∈ S := by
  let a := polar 1 (-((d : ℝ)-1) * mid θ)
  have hn : vec r θ ≠ 0 := nonzero_of_coord (i := 0) (polar_ne (hr 0) (θ 0))
  obtain ⟨u,hu,hd,hS⟩ := hs.arc hv hn a
  have h (i : Fin 3) : ∃ R T : ℝ → ℝ, R 0 = r i ∧ T 0 = θ i ∧
      HasDerivAt R (r (i+1)^d * Real.cos (beta d θ i)) 0 ∧
      HasDerivAt T (r (i+1)^d / r i * Real.sin (beta d θ i)) 0 ∧
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), u (t : ℂ) i = polar (R t) (T t)) := by
    have hv0 : u ((0 : ℝ) : ℂ) i = polar (r i) (θ i) := by rw [Complex.ofReal_zero,hu]; rfl
    have he : (a • J d (vec r θ)) i = polar (r (i+1)^d) (beta d θ i + θ i) := by
      simp only [Pi.smul_apply,smul_eq_mul,a,J,vec,polar_pow,polar_mul,one_mul,beta]
      congr 1
      ring
    have hd' : HasDerivAt (fun z => u z i) ((a • J d (vec r θ)) i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [he] at hd'
    apply hasDeriv_polar (v := fun t : ℝ => u t i) (hr i) hv0
    exact HasDerivAt.comp_ofReal (e := fun z => u z i) (by rwa [Complex.ofReal_zero])
  choose R T hR hT hdR hdT ht using h
  refine ⟨fun t i => R i t,fun t i => T i t,funext hR,funext hT,hdR,hdT,?_⟩
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt (x := 0) |>.tendsto
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, u (t : ℂ) i = polar (R i t) (T i t) :=
    eventually_all.mpr ht
  filter_upwards [hc.eventually hS,he] with t hs' ht'
  exact (show u (t : ℂ) = vec (fun i => R i t) (fun i => T i t) from funext ht') ▸ hs'

end Levi.CP2.Jouanolou
