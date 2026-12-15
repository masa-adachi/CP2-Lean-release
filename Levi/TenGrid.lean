import Levi.TenSection

/-!
# Homogeneous grid sections for a family of slopes

Center the affine Lagrange grid at o. Each summand uses the numerator
of a single slope and the denominators of all the other slopes, so the
multidegree of the section is independent of the chosen index.
-/
noncomputable section
namespace Levi.CP2.Ten
open DiscCover

private def axes (i : Fin 3) (o : D₂) (v : Vec) : Vec :=
  ![v (i+1) - o.1 * v i, v (i+2) - o.2 * v i, v i]

private theorem axes_diff (i : Fin 3) (o : D₂) : Differentiable ℂ (axes i o) := by
  apply differentiable_pi.mpr
  intro j
  fin_cases j
  · exact (differentiable_apply _).sub ((differentiable_apply _).const_mul o.1)
  · exact (differentiable_apply _).sub ((differentiable_apply _).const_mul o.2)
  · exact differentiable_apply _

private theorem axes_hom (i : Fin 3) (o : D₂) (v : Vec) (c : ℂ) :
    axes i o (c • v) = c • axes i o v := by
  funext j
  fin_cases j <;> simp [axes] <;> ring

private theorem axes_rep (i : Fin 3) (o z : D₂) :
    axes i o (rep i (o+z)) = ![z.1,z.2,1] := by
  simp [axes]

variable {m n : ℕ}

private theorem eval_diff (j : Fin m) (l : Fin 3) :
    Differentiable ℂ (fun p : Vec × (Fin m → Vec) => p.2 j l) :=
  (show Differentiable ℂ (fun v : Vec => v l) from differentiable_apply l).comp
    ((show Differentiable ℂ (fun w : Fin m → Vec => w j) from differentiable_apply j).comp
      (show Differentiable ℂ (fun p : Vec × (Fin m → Vec) => p.2) from differentiable_snd))

private theorem den_prod_diff (s : Finset (Fin m)) (l : Fin 3) :
    Differentiable ℂ (fun p : Vec × (Fin m → Vec) => ∏ j ∈ s, p.2 j l) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (eval_diff j l).mul ih

def component (τ : Equiv.Perm (Fin 3)) (o : D₂) (k : Fin m × Grid n) :
    Section m (n+n) where
  ev v w := basis k.2 (axes (τ 0) o v) * (-(w k.1 (τ 1))) *
    ∏ j ∈ Finset.univ.erase k.1, w j (τ 2)
  hol := (((basis_hol k.2).comp ((axes_diff (τ 0) o).comp differentiable_fst)).mul
    (eval_diff k.1 (τ 1)).neg).mul (den_prod_diff _ (τ 2))
  hom := by
    intro c u v w
    simp only [axes_hom,basis_hom,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ k.1)]
    ring

theorem component_eq (τ : Equiv.Perm (Fin 3)) (o : D₂) (k : Fin m × Grid n)
    (z : D₂) (w : Fin m → Vec) (hw : ∀ j, w j (τ 2) = 1) :
    (component τ o k).ev (rep (τ 0) (o+z)) w = basis k.2 ![z.1,z.2,1] * (-(w k.1 (τ 1))) := by
  simp [component,axes_rep,hw]

end Levi.CP2.Ten
