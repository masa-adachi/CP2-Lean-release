import Levi.CofactorIdentities

/-!
# Divergence of the holomorphic Cramer numerators

The two mixed derivatives cancel by symmetry. Differentiating the
first column contributes the same negative minor in both directions.
-/

noncomputable section
namespace Levi.CP2.ConeMetric

variable {H : Pair → Vec} {x : Pair}

/-- The two partial derivatives of the lift commute at the chosen point. -/
theorem col_mixed (ha : AnalyticAt ℂ H x) :
    fderiv ℂ (colY H) x (1,0) = fderiv ℂ (colX H) x (0,1) := by
  have hd (u v : Pair) : fderiv ℂ (fun y => fderiv ℂ H y u) x v =
      fderiv ℂ (fderiv ℂ H) x v u := by
    rw [(ha.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]
  unfold colY colX
  rw [hd,hd]
  exact ha.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) _ _

private def wedge (a b : Vec) (j : Fin 3) :=
  a (j+1) * b (j+2) - a (j+2) * b (j+1)

private theorem wedge_fderiv {A B : Pair → Vec}
    (ha : DifferentiableAt ℂ A x) (hb : DifferentiableAt ℂ B x) (j : Fin 3) (v : Pair) :
    fderiv ℂ (fun y => wedge (A y) (B y) j) x v =
      wedge (fderiv ℂ A x v) (B x) j + wedge (A x) (fderiv ℂ B x v) j := by
  have coord {f : Pair → Vec} (h : DifferentiableAt ℂ f x) (k : Fin 3) :
      HasFDerivAt (fun y => f y k)
        ((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).comp (fderiv ℂ f x)) x :=
    (ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).hasFDerivAt.comp x h.hasFDerivAt
  have hd := ((coord ha (j+1)).mul (coord hb (j+2))).sub
    ((coord ha (j+2)).mul (coord hb (j+1)))
  unfold wedge
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  ring

private theorem first_cof (H : Pair → Vec) (j : Fin 3) (x : Pair) :
    (cof H j x).1 = -wedge (H x) (colY H x) j := by
  fin_cases j <;>
    simp (config := { decide := true }) [cof,det3,unitVec,wedge,Pi.single_apply] <;> ring!

private theorem second_cof (H : Pair → Vec) (j : Fin 3) (x : Pair) :
    (cof H j x).2 = wedge (H x) (colX H x) j := by
  fin_cases j <;>
    simp (config := { decide := true }) [cof,det3,unitVec,wedge,Pi.single_apply] <;> ring!

private theorem minor0_wedge (H : Pair → Vec) (j : Fin 3) (x : Pair) :
    minor0 H j x = wedge (colX H x) (colY H x) j := by
  fin_cases j <;>
    simp (config := { decide := true }) [minor0,det3,unitVec,wedge,Pi.single_apply]

theorem cof_div (ha : AnalyticAt ℂ H x) (j : Fin 3) :
    holoDiv (cof H j) x = -2 * minor0 H j x := by
  have hd := (cof_analytic ha j).differentiableAt.hasFDerivAt
  have h1 : (fderiv ℂ (cof H j) x (1,0)).1 =
      fderiv ℂ (fun y => (cof H j y).1) x (1,0) := by rw [hd.fst.fderiv]; rfl
  have h2 : (fderiv ℂ (cof H j) x (0,1)).2 =
      fderiv ℂ (fun y => (cof H j y).2) x (0,1) := by rw [hd.snd.fderiv]; rfl
  rw [holoDiv,h1,h2,funext (first_cof H j),funext (second_cof H j),fderiv_neg,
    ContinuousLinearMap.neg_apply,
    wedge_fderiv ha.differentiableAt (colY_analytic ha).differentiableAt,
    wedge_fderiv ha.differentiableAt (colX_analytic ha).differentiableAt,
    col_mixed ha,minor0_wedge]
  unfold wedge colX colY
  ring

end Levi.CP2.ConeMetric
