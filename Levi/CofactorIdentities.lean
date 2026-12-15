import Levi.ConeCofactor

/-!
# Cofactor identities on a projective flow box

The polynomial identities hold even if the three columns are dependent.
Analyticity of the columns, hence of their minors, is local.
-/

noncomputable section
namespace Levi.CP2.ConeMetric

/-- The adjugate identity for the columns of a three-dimensional matrix. -/
theorem det3_cramer (a b c d : Vec) :
    det3 a d c • b + det3 a b d • c = det3 a b c • d - det3 d b c • a := by
  funext k
  fin_cases k <;> simp [det3] <;> ring

theorem cramer (H : Pair → Vec) (j : Fin 3) (x : Pair) :
    fderiv ℂ H x (cof H j x) = delta H x • unitVec j - minor0 H j x • H x := by
  have decomp (w : Pair) : w = w.1 • ((1,0) : Pair) + w.2 • ((0,1) : Pair) := by
    ext <;> simp
  rw [decomp (cof H j x),map_add,map_smul,map_smul]
  exact det3_cramer (H x) (colX H x) (colY H x) (unitVec j)

theorem cof_sum (H : Pair → Vec) (x : Pair) :
    ∑ j : Fin 3, H x j • cof H j x = 0 := by
  ext <;> simp [Fin.sum_univ_three,cof,det3,unitVec,Pi.single_apply] <;> ring

variable {H : Pair → Vec} {x : Pair}

theorem colX_analytic (ha : AnalyticAt ℂ H x) : AnalyticAt ℂ (colX H) x :=
  ((ContinuousLinearMap.apply ℂ Vec ((1,0) : Pair)).analyticAt _).comp
    (f := fderiv ℂ H) ha.fderiv

theorem colY_analytic (ha : AnalyticAt ℂ H x) : AnalyticAt ℂ (colY H) x :=
  ((ContinuousLinearMap.apply ℂ Vec ((0,1) : Pair)).analyticAt _).comp
    (f := fderiv ℂ H) ha.fderiv

theorem det3_analytic {A B C : Pair → Vec}
    (ha : AnalyticAt ℂ A x) (hb : AnalyticAt ℂ B x) (hc : AnalyticAt ℂ C x) :
    AnalyticAt ℂ (fun y => det3 (A y) (B y) (C y)) x := by
  have coord {f : Pair → Vec} (h : AnalyticAt ℂ f x) (j : Fin 3) :
      AnalyticAt ℂ (fun y => f y j) x :=
    ((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp h
  have minor (i j : Fin 3) : AnalyticAt ℂ
      (fun y => B y i * C y j - B y j * C y i) x :=
    ((coord hb i).mul (coord hc j)).sub ((coord hb j).mul (coord hc i))
  exact (((coord ha 0).mul (minor 1 2)).sub
    ((coord ha 1).mul (minor 0 2))).add ((coord ha 2).mul (minor 0 1))

theorem cof_analytic (ha : AnalyticAt ℂ H x) (j : Fin 3) :
    AnalyticAt ℂ (cof H j) x :=
  (det3_analytic ha (analyticAt_const (v := unitVec j)) (colY_analytic ha)).prod
    (det3_analytic ha (colX_analytic ha) (analyticAt_const (v := unitVec j)))

theorem delta_analytic (ha : AnalyticAt ℂ H x) : AnalyticAt ℂ (delta H) x :=
  det3_analytic ha (colX_analytic ha) (colY_analytic ha)

end Levi.CP2.ConeMetric
