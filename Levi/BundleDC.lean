import Levi.BundlePull

/-!
# Twice the holomorphic differential of a real scalar

Real continuous linear maps are used for compatibility with the
exterior derivative. The form evaluated on a vector is complex linear
in the vector, and pulls back along holomorphic changes of coordinates.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Topology
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def dc (f : X → ℝ) (x : X) : Cov X :=
  Complex.ofRealCLM.comp (fderiv ℝ f x) -
    Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ f x)).comp
      (Complex.I • ContinuousLinearMap.id ℝ X)

theorem dc_apply (f : X → ℝ) (x v : X) :
    dc f x v = (fderiv ℝ f x v : ℂ) - Complex.I * (fderiv ℝ f x (Complex.I • v) : ℂ) := rfl

theorem dc_smul (f : X → ℝ) (x : X) (c : ℂ) (v : X) : dc f x (c • v) = c * dc f x v := by
  have expand (b : ℂ) : b • v = b.re • v + b.im • (Complex.I • v) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • v) (Complex.re_add_im b).symm
  rw [dc_apply,← mul_smul,expand c,expand (Complex.I*c),Complex.I_mul_re,Complex.I_mul_im,
    dc_apply]
  simp only [map_add,map_smul,smul_eq_mul]
  apply Complex.ext <;> simp

theorem dc_pull {g : X → Y} {f : Y → ℝ} {x : X}
    (hg : DifferentiableAt ℂ g x) (hf : DifferentiableAt ℝ f (g x)) :
    dc (f ∘ g) x = pull g (dc f) x := by
  ext1 v
  rw [dc_apply,fderiv_comp x hf (hg.restrictScalars ℝ),pull,
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hI : ((fderiv ℂ g x).restrictScalars ℝ) (Complex.I • v) =
      Complex.I • ((fderiv ℂ g x).restrictScalars ℝ) v := map_smul (fderiv ℂ g x) _ _
  simp only [dc_apply,ContinuousLinearMap.comp_apply,hI]

variable {f g : X → ℝ} {x : X}

theorem dc_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (dc f) x := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have h := (contDiffAt_const (c := Complex.ofRealCLM)).clm_comp hd
  let mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hm : ContDiffAt ℝ ∞ (fun _ : X => mulI) x := contDiffAt_const
  exact h.sub (hm.clm_comp
    (h.clm_comp (contDiffAt_const (c := Complex.I • ContinuousLinearMap.id ℝ X))))

theorem dc_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dc (fun y => f y + g y) x = dc f x + dc g x := by
  ext1 v
  rw [dc_apply, fderiv_add hf hg]
  simp only [dc_apply,ContinuousLinearMap.add_apply,Complex.ofReal_add]
  ring

theorem dc_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dc (fun y => f y - g y) x = dc f x - dc g x := by
  ext1 v
  rw [dc_apply, fderiv_sub hf hg]
  simp only [dc_apply,ContinuousLinearMap.sub_apply,Complex.ofReal_sub]
  ring

theorem dc_germ (h : f =ᶠ[𝓝 x] g) : dc f x = dc g x := by
  rw [dc,dc,h.fderiv_eq]

end Levi.CP2.Bundle
