import Levi.ConeMetric
import Levi.DiskCurvature

/-!
# Pulling back the two-jet of a scalar by an affine-coordinate curve

At a fixed point of the curve the first and second directional derivatives
of the pullback depend continuously on the two-jet of the scalar. The
second derivative retains the term involving the acceleration of the curve.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse Levi.Dirichlet
open scoped ContDiff

abbrev ScalarJet := Covariant 1 × Covariant 2

def scalarJet (u : Plane4 → ℝ) (x : Plane4) : ScalarJet :=
  (iteratedFDeriv ℝ 1 u x, iteratedFDeriv ℝ 2 u x)

def pullFirst (c : ℂ → Plane4) (v : ℂ) (p : ScalarJet) : ℝ :=
  p.1 (fun _ => fderiv ℝ c 0 v)

def pullSecond (c : ℂ → Plane4) (v : ℂ) (p : ScalarJet) : ℝ :=
  p.1 (fun _ => fderiv ℝ (fun z => fderiv ℝ c z v) 0 v) +
    p.2 (fun _ => fderiv ℝ c 0 v)

private theorem continuous_evaluation (k : ℕ) (w : Plane4) :
    Continuous (fun p : Covariant k => p (fun _ => w)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Plane4) ℝ (fun _ => w)).continuous

theorem continuous_pullFirst (c : ℂ → Plane4) (v : ℂ) : Continuous (pullFirst c v) :=
  (continuous_evaluation 1 _).comp continuous_fst

theorem continuous_pullSecond (c : ℂ → Plane4) (v : ℂ) : Continuous (pullSecond c v) :=
  ((continuous_evaluation 1 _).comp continuous_fst).add
    ((continuous_evaluation 2 _).comp continuous_snd)

variable {c : ℂ → Plane4} {u : Plane4 → ℝ}

theorem pullFirst_eq (hc : ContDiffAt ℝ ∞ c 0) (hu : ContDiffAt ℝ ∞ u (c 0)) (v : ℂ) :
    fderiv ℝ (u ∘ c) 0 v = pullFirst c v (scalarJet u (c 0)) := by
  rw [fderiv_comp 0 (hu.differentiableAt (by simp)) (hc.differentiableAt (by simp))]
  exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := u) (x := c 0)
    (fun _ => fderiv ℝ c 0 v)).symm

theorem pullSecond_eq (hc : ContDiffAt ℝ ∞ c 0) (hu : ContDiffAt ℝ ∞ u (c 0)) (v : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (u ∘ c) z v) 0 v = pullSecond c v (scalarJet u (c 0)) := by
  have he : (fun z => fderiv ℝ (u ∘ c) z v) =ᶠ[𝓝 0]
      (fun z => fderiv ℝ u (c z) (fderiv ℝ c z v)) := by
    filter_upwards [(hc.of_le (m := 1) (by simp)).eventually (by simp),
      hc.continuousAt.tendsto.eventually
        ((hu.of_le (m := 1) (by simp)).eventually (by simp))] with z hcz huz
    exact DFunLike.congr_fun
      (fderiv_comp z (huz.differentiableAt le_rfl) (hcz.differentiableAt le_rfl)) v
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hf := hd.hasFDerivAt.comp (0 : ℂ) (hc.differentiableAt (by simp)).hasFDerivAt
  have hg : DifferentiableAt ℝ (fun z => fderiv ℝ c z v) 0 :=
    ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [he.fderiv_eq]
  simp only [pullSecond,scalarJet,iteratedFDeriv_one_apply,iteratedFDeriv_two_apply]
  exact DFunLike.congr_fun (hf.clm_apply hg.hasFDerivAt).fderiv v

def pullLap (c : ℂ → Plane4) (p : ScalarJet) :=
  pullSecond c 1 p + pullSecond c Complex.I p

def pullDirSq (c : ℂ → Plane4) (p : ScalarJet) :=
  (pullFirst c 1 p)^2 + (pullFirst c Complex.I p)^2

theorem continuous_pullLap (c : ℂ → Plane4) : Continuous (pullLap c) :=
  (continuous_pullSecond c 1).add (continuous_pullSecond c Complex.I)

theorem continuous_pullDirSq (c : ℂ → Plane4) : Continuous (pullDirSq c) :=
  ((continuous_pullFirst c 1).pow 2).add ((continuous_pullFirst c Complex.I).pow 2)

theorem pullLap_eq {f : ℂ → ℝ} (he : f =ᶠ[𝓝 0] (u ∘ c))
    (hc : ContDiffAt ℝ ∞ c 0) (hu : ContDiffAt ℝ ∞ u (c 0)) :
    planarLap f 0 = pullLap c (scalarJet u (c 0)) := by
  rw [planarLap_congr he,planarLap,pullLap,pullSecond_eq hc hu,pullSecond_eq hc hu]

theorem pullDirSq_eq {f : ℂ → ℝ} (he : f =ᶠ[𝓝 0] (u ∘ c))
    (hc : ContDiffAt ℝ ∞ c 0) (hu : ContDiffAt ℝ ∞ u (c 0)) :
    dirSq f = pullDirSq c (scalarJet u (c 0)) := by
  rw [dirSq,he.fderiv_eq,pullDirSq,pullFirst_eq hc hu,pullFirst_eq hc hu]

end Levi.CP2.ConeMetric
