import Levi.ProjectiveLift

/-!
# The local lift of the plaque differential in §6

The coefficient of the lifted form is twice the complex derivative
of the real plaque potential along its first coordinate. The splitting
coefficient multiplies the transverse coordinate. Antisymmetrizing the
full derivative gives a direct norm estimate for the exterior derivative.
-/

noncomputable section
namespace Levi.CP2

def eta (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z : PlanePair) : PlanePair →L[ℝ] ℂ :=
  ((fderiv ℝ q z (1,0) : ℂ) - Complex.I * (fderiv ℝ q z (Complex.I,0) : ℂ)) •
    (ContinuousLinearMap.fst ℝ ℂ ℂ + b z • ContinuousLinearMap.snd ℝ ℂ ℂ)

def etaExterior (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z : PlanePair) :
    PlanePair →L[ℝ] PlanePair →L[ℝ] ℂ :=
  fderiv ℝ (eta q b) z - (fderiv ℝ (eta q b) z).flip

theorem eta_horizontal (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z : PlanePair) (w : ℂ) :
    eta q b z (w,0) =
      ((fderiv ℝ q z (1,0) : ℂ) - Complex.I * (fderiv ℝ q z (Complex.I,0) : ℂ)) * w := by
  simp [eta]

theorem etaExterior_apply (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z u v : PlanePair) :
    etaExterior q b z u v = fderiv ℝ (eta q b) z u v - fderiv ℝ (eta q b) z v u := rfl

theorem etaExterior_swap (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z u v : PlanePair) :
    etaExterior q b z u v = -etaExterior q b z v u := by
  rw [etaExterior_apply,etaExterior_apply,neg_sub]

@[simp] theorem etaExterior_self (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z u : PlanePair) :
    etaExterior q b z u u = 0 := by rw [etaExterior_apply,sub_self]

theorem etaExterior_le (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z : PlanePair) :
    ‖etaExterior q b z‖ ≤ 2 * ‖fderiv ℝ (eta q b) z‖ := by
  unfold etaExterior
  refine (norm_sub_le (fderiv ℝ (eta q b) z) (fderiv ℝ (eta q b) z).flip).trans_eq ?_
  rw [ContinuousLinearMap.opNorm_flip,two_mul]

theorem eta_lift {b : PlanePair → ℂ} {z : PlanePair} (q : PlanePair → ℝ)
    (hb : ContDiffAt ℝ 1 b z) :
    ∃ F H : PlanePair → (PlanePair →L[ℝ] ℂ), ContDiffAt ℝ 1 F z ∧ ContDiffAt ℝ 1 H z ∧
      eta q b = plaqueLift q F H := by
  let F (y : PlanePair) := ContinuousLinearMap.fst ℝ ℂ ℂ + b y • ContinuousLinearMap.snd ℝ ℂ ℂ
  let L : ℂ →L[ℝ] (PlanePair →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.snd ℝ ℂ ℂ)).restrictScalars ℝ
  have hF : ContDiffAt ℝ 1 F z := contDiffAt_const.add (L.contDiff.contDiffAt.comp z hb)
  let J := (-Complex.I) • ContinuousLinearMap.id ℝ (PlanePair →L[ℝ] ℂ)
  refine ⟨F,fun y => (-Complex.I) • F y,hF,J.contDiff.contDiffAt.comp z hF,?_⟩
  funext y
  apply ContinuousLinearMap.ext
  intro w
  simp only [eta,plaqueLift,F,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.real_smul,smul_eq_mul]
  ring

theorem eta_smooth {q : PlanePair → ℝ} {b : PlanePair → ℂ} {z : PlanePair}
    (hq : ContDiffAt ℝ 2 q z) (hb : ContDiffAt ℝ 1 b z) :
    ContDiffAt ℝ 1 (eta q b) z := by
  obtain ⟨F,H,hF,hH,he⟩ := eta_lift q hb
  have hd (w : PlanePair) : ContDiffAt ℝ 1 (fun y => fderiv ℝ q y w) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  rw [he]
  exact ((hd _).smul hF).add ((hd _).smul hH)

end Levi.CP2
