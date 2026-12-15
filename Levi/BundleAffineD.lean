import Levi.BundleXi
import Levi.AffineSymbol

/-!
# The exterior derivative in an affine patch

The representative of an affine point has the selected homogeneous
coordinate fixed to one. Thus each coordinate vector lifts to an axis of
the cone, and the coordinate divergence samples the exterior derivative.
-/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric
open scoped ContDiff Manifold

def coordDiv (m : Fin 3) (X : Vec → Vec → Vec → Vec → ℂ) (z : PlanePair) : ℝ :=
  fderiv ℝ (fun y => (X (rep m y) (Complex.I • eps (m+1)) (eps (m+2))
    (Complex.I • eps (m+2))).re) z (1,0) -
  fderiv ℝ (fun y => (X (rep m y) (eps (m+1)) (eps (m+2))
    (Complex.I • eps (m+2))).re) z (Complex.I,0) +
  fderiv ℝ (fun y => (X (rep m y) (eps (m+1)) (Complex.I • eps (m+1))
    (Complex.I • eps (m+2))).re) z (0,1) -
  fderiv ℝ (fun y => (X (rep m y) (eps (m+1)) (Complex.I • eps (m+1))
    (eps (m+2))).re) z (0,Complex.I)


variable {X : Vec → Vec → Vec → Vec → ℂ} {z : PlanePair}

theorem rep_axis₁ (m : Fin 3) (z : PlanePair) (c : ℂ) :
    fderiv ℝ (rep m) z (c,0) = c • eps (m+1) := by
  rw [((rep_analytic m z).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ (rep m) z (c,0) = _
  funext k
  rw [rep_fderiv]
  by_cases h : k = m+1
  · subst k
    simp [eps,show m+1 ≠ m from (show ∀ i : Fin 3, i+1 ≠ i by decide) m]
  · simp [eps,Pi.single_apply,h]

theorem rep_axis₂ (m : Fin 3) (z : PlanePair) (c : ℂ) :
    fderiv ℝ (rep m) z (0,c) = c • eps (m+2) := by
  rw [((rep_analytic m z).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ (rep m) z (0,c) = _
  funext k
  rw [rep_fderiv]
  have h₁ := (show ∀ i : Fin 3, i+2 ≠ i by decide) m
  have h₂ := (show ∀ i : Fin 3, i+2 ≠ i+1 by decide) m
  rcases (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 by decide) m k with h|h|h <;>
    subst k <;> simp [eps,Pi.single_apply,h₁,h₂,h₁.symm,h₂.symm]

theorem coordDiv_eq (m : Fin 3)
    (hs : ∀ p q r, ContDiffAt ℝ ∞ (fun v => X v p q r) (rep m z)) :
    coordDiv m X z = (sample (dThree X (rep m z)) (m+1) (m+2)).re := by
  have hd (p q r : Vec) (s : PlanePair) :
      fderiv ℝ (fun y => (X (rep m y) p q r).re) z s =
        (fderiv ℝ (fun v => X v p q r) (rep m z) (fderiv ℝ (rep m) z s)).re := by
    have hr := ((rep_analytic m z).differentiableAt.restrictScalars ℝ).hasFDerivAt
    have he := ((hs p q r).differentiableAt (by simp)).hasFDerivAt.comp z hr
    exact DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp z he).fderiv s
  simp only [coordDiv,hd,rep_axis₁,rep_axis₂,one_smul,sample,dThree,Complex.sub_re,Complex.add_re]

theorem dThree_weight {v : Vec} {f : Vec → ℝ}
    (hs : ∀ p q r, ContDiffAt ℝ ∞ (fun y => X y p q r) v)
    (hf : ContDiffAt ℝ ∞ f v) (p q r s : Vec) :
    dThree (fun y i j k => (f y : ℂ) * X y i j k) v p q r s =
      (f v : ℂ) * dThree X v p q r s + flux f X v p q r s := by
  have hg := Complex.ofRealCLM.hasFDerivAt.comp v (hf.differentiableAt (by simp)).hasFDerivAt
  have he (i j k t : Vec) :
      fderiv ℝ (fun y => (f y : ℂ) * X y i j k) v t =
        (f v : ℂ) * fderiv ℝ (fun y => X y i j k) v t +
        (fderiv ℝ f v t : ℂ) * X v i j k := by
    have h := DFunLike.congr_fun
      (hg.mul ((hs i j k).differentiableAt (by simp)).hasFDerivAt).fderiv t
    simpa [mul_comm] using h
  simp only [dThree,he,flux]
  ring

theorem coordDiv_weight (m : Fin 3)
    (hs : ∀ p q r, ContDiffAt ℝ ∞ (fun v => X v p q r) (rep m z))
    {w : P → ℝ} (hw : SmoothScalarAt w ((chart m).symm z)) :
    coordDiv m (fun v p q r => (w (point v) : ℂ) * X v p q r) z =
      w ((chart m).symm z) * (sample (dThree X (rep m z)) (m+1) (m+2)).re +
        (sample (flux (w ∘ point) X (rep m z)) (m+1) (m+2)).re := by
  have hp : point (rep m z) = (chart m).symm z := point_eq (rep_ne m z)
  have hf := smooth_lift (f := w) (rep_ne m z) (by rwa [hp])
  have he (p q r : Vec) :
      ContDiffAt ℝ ∞ (fun y => (w (point y) : ℂ) * X y p q r) (rep m z) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf).mul (hs p q r)
  rw [coordDiv_eq m he]
  unfold sample
  rw [dThree_weight (f := fun y => w (point y)) hs hf,Complex.add_re,Complex.re_ofReal_mul,hp]
  rfl

end Levi.CP2.Bundle
