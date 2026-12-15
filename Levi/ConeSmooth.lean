import Levi.ConeMetric
import Levi.NoEquation

/-!
# Smooth cone expressions

Regard each coordinate line as a joint function of its base point and
the complex parameter. Differentiating only in the parameter preserves
joint smoothness, so the second derivatives are smooth in the base point.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Levi.Transverse
open scoped ContDiff

variable {f : P → ℝ} {v : Vec} {t : P → ℂ}

theorem weight_smooth (v : Vec) : ContDiffAt ℝ ∞ weight v := by
  exact ContDiffAt.sum (f := fun j (w : Vec) => ‖w j‖ ^ 2)
    (fun j _ => (contDiff_apply ℝ ℂ j).contDiffAt.norm_sq ℂ)

theorem massAt_smooth {d : ℕ} (F : Form d) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (massAt F) v := by
  have ha : ContDiffAt ℝ ∞ F.A v :=
    contDiffAt_pi.mpr fun j => (F.analytic j v).contDiffAt.restrict_scalars ℝ
  exact ((weight_smooth _).comp v ha).div ((weight_smooth v).pow (d+1))
    (pow_ne_zero _ (weight_pos hv).ne')

private theorem axis_joint (v : Vec) (j : Fin 3) :
    ContDiffAt ℂ ∞ (fun p : Vec × ℂ => axis p.1 j p.2) (v,0) :=
  contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)

private theorem line_joint (h : ContDiffAt ℝ ∞ (f ∘ point) v) (j : Fin 3) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun w => line f w j)) (v,0) := by
  have h₀ : ContDiffAt ℝ ∞ (f ∘ point) (axis v j 0) := by simpa
  exact h₀.comp (g := f ∘ point) (f := fun p : Vec × ℂ => axis p.1 j p.2)
    (v,0) ((axis_joint v j).restrict_scalars ℝ)

private theorem dir_joint (h : ContDiffAt ℝ ∞ (f ∘ point) v) (j : Fin 3) (u : ℂ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun w z => fderiv ℝ (line f w j) z u)) (v,0) := by
  have h₀ : ContDiffAt ℝ ∞
      (Function.uncurry (fun p : Vec × ℂ => line f p.1 j)) ((v,0),0) :=
    (line_joint h j).comp (g := Function.uncurry (fun w => line f w j))
      (f := fun p : (Vec × ℂ) × ℂ => (p.1.1,p.2)) ((v,0),0)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h₀.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

theorem lapAt_smooth (h : ContDiffAt ℝ ∞ (f ∘ point) v) : ContDiffAt ℝ ∞ (lapAt f) v := by
  apply (weight_smooth v).mul
  refine ContDiffAt.sum (f := fun j w => planarLap (line f w j) 0) ?_
  intro j _
  have hs (u : ℂ) : ContDiffAt ℝ ∞
      (fun w => fderiv ℝ (fun z => fderiv ℝ (line f w j) z u) 0 u) v :=
    ((dir_joint h j u).fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const
      (by simp)).clm_apply contDiffAt_const
  exact (hs 1).add (hs Complex.I)

theorem gradSqAt_smooth (h : ContDiffAt ℝ ∞ (f ∘ point) v) :
    ContDiffAt ℝ ∞ (gradSqAt f) v := by
  apply (weight_smooth v).mul
  refine ContDiffAt.sum (f := fun j w => dirSq (line f w j)) ?_
  intro j _
  have hs (u : ℂ) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (line f w j) 0 u) v :=
    ((line_joint h j).fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const
      (by simp)).clm_apply contDiffAt_const
  exact ((hs 1).pow 2).add ((hs Complex.I).pow 2)

theorem transSq_smooth (h : AnalyticAt ℂ (t ∘ point) v) :
    ContDiffAt ℝ ∞ (transSq t) v := by
  apply (weight_smooth v).mul
  refine ContDiffAt.sum (f := fun j w => ‖deriv (line t w j) 0‖ ^ 2) ?_
  intro j _
  have h₀ : ContDiffAt ℂ ∞ (t ∘ point) (axis v j 0) := by
    rw [axis_zero]
    exact h.contDiffAt
  have hs : ContDiffAt ℂ ∞ (Function.uncurry (fun w => line t w j)) (v,0) :=
    h₀.comp (g := t ∘ point) (f := fun p : Vec × ℂ => axis p.1 j p.2)
      (v,0) (axis_joint v j)
  have hd : ContDiffAt ℂ ∞ (fun w => deriv (line t w j) 0) v :=
    (hs.fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const
      (by simp)).clm_apply contDiffAt_const
  exact (hd.restrict_scalars ℝ).norm_sq ℂ

end Levi.CP2.ConeMetric
