import Levi.BundleWedge
import Mathlib.Tactic.FinCases

/-! # The oriented Jacobian of a wedge of two two-forms -/

noncomputable section
namespace Levi.CP2.Bundle
open Levi.FlowBox

variable (A D : Two PlanePair) (ha : ∀ u v, A u v = -A v u) (hd : ∀ u v, D u v = -D v u)

private def wedgeML : MultilinearMap ℝ (fun _ : Fin 4 => PlanePair) ℂ :=
  MultilinearMap.mk' (fun v => wedge A D (v 0) (v 1) (v 2) (v 3))
    (by
      intro v i x y
      fin_cases i <;> simp [Function.update, wedge] <;> ring)
    (by
      intro v i r x
      fin_cases i <;> simp [Function.update, wedge, Complex.real_smul] <;> ring)

include ha hd in
private theorem wedge_repeat (v : Fin 4 → PlanePair) (i j : Fin 4) (he : v i = v j)
    (hne : i ≠ j) : wedge A D (v 0) (v 1) (v 2) (v 3) = 0 := by
  have hA (x) : A x x = 0 := CharZero.eq_neg_self_iff.mp (ha x x)
  have hD (x) : D x x = 0 := CharZero.eq_neg_self_iff.mp (hd x x)
  wlog hlt : i < j generalizing i j
  · exact this j i he.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  fin_cases i <;> fin_cases j <;> try exact False.elim ((by decide : ¬ _) hlt)
  all_goals
    norm_num [show (⟨2,by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3,by decide⟩ : Fin 4) = 3 from rfl] at he
    simp only [wedge, he, hA, hD]
  · ring
  · rw [ha (v 2) (v 1),hd (v 2) (v 1)]
    ring
  · rw [ha (v 3) (v 1),hd (v 3) (v 1),ha (v 3) (v 2),hd (v 3) (v 2)]
    ring
  · ring
  · rw [ha (v 3) (v 2),hd (v 3) (v 2)]
    ring
  · ring

private def wedgeAlt (ha : ∀ u v, A u v = -A v u) (hd : ∀ u v, D u v = -D v u) :
    PlanePair [⋀^Fin 4]→ₗ[ℝ] ℂ where
  toMultilinearMap := wedgeML A D
  map_eq_zero_of_eq' := wedge_repeat A D ha hd

private theorem alt_comp (f : PlanePair [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (T : PlanePair →ₗ[ℝ] PlanePair) (v : Fin 4 → PlanePair) :
    f (T ∘ v) = T.det * f v := by
  let e := Module.finBasisOfFinrankEq ℝ PlanePair (n := 4)
    (by simp [PlanePair, Module.finrank_prod])
  rw [f.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_comp]
  ring

include ha hd in
theorem linear_wedge (T : PlanePair →L[ℝ] PlanePair) :
    wedge A D (T (1,0)) (T (Complex.I,0)) (T (0,1)) (T (0,Complex.I)) =
      (T.det : ℂ) * top A D := by
  let v : Fin 4 → PlanePair := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]
  let f := wedgeAlt A D ha hd
  rw [← Complex.real_smul]
  change f (T.toLinearMap ∘ v) = T.toLinearMap.det • f v
  apply Complex.ext
  · exact (alt_comp (Complex.reLm.compAlternatingMap f) T.toLinearMap v).trans
      (map_smul Complex.reLm T.toLinearMap.det (f v)).symm
  · exact (alt_comp (Complex.imLm.compAlternatingMap f) T.toLinearMap v).trans
      (map_smul Complex.imLm T.toLinearMap.det (f v)).symm

include ha hd in
theorem rotate_wedge {z : PlanePair} (hz : z.1 ≠ 0) :
    let T := fderiv ℝ rotateCoord z
    wedge A D (T (1,0)) (T (Complex.I,0)) (T (0,1)) (T (0,Complex.I)) =
      (↑(‖z.1‖ ^ (6:ℕ)) : ℂ)⁻¹ * top A D := by
  have hn : 0 ≤ (fderiv ℝ rotateCoord z).det := by
    rw [((rotate_diff z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
    change 0 ≤ ((fderiv ℂ rotateCoord z).toLinearMap.restrictScalars ℝ).det
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, ← Complex.sq_norm]
    exact sq_nonneg _
  have he := rotate_det z hz
  rw [abs_of_nonneg hn] at he
  dsimp only
  rw [linear_wedge A D ha hd, he, Complex.ofReal_inv]

end Levi.CP2.Bundle
