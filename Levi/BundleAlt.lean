import Levi.BundleContract

/-! # Alternation of the curvature square and cutoff flux -/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ComplexConjugate

variable {d : ℕ}

theorem topAlt_square (a : One Vec) (v : Vec) : TopAlt (wedge (dOne a v) (dOne a v)) := by
  constructor
  · intros
    simp only [wedge,map_add,ContinuousLinearMap.add_apply]
    ring
  · intros
    simp only [wedge,map_smul,ContinuousLinearMap.smul_apply,Complex.real_smul]
    ring
  all_goals
    intros
    simp only [wedge,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
    ring

structure TriAlt (X : Vec → Vec → Vec → ℂ) : Prop where
  add : ∀ a a' b c, X (a+a') b c = X a b c + X a' b c
  smul : ∀ (r : ℝ) a b c, X (r • a) b c = (r : ℂ) * X a b c
  swap12 : ∀ a b c, X a b c = -X b a c
  swap23 : ∀ a b c, X a b c = -X a c b

theorem triAlt_cs (a b : One Vec) (v : Vec) : TriAlt (cs a b v) := by
  constructor
  · intros
    simp only [cs,alt,map_add,ContinuousLinearMap.add_apply]
    ring
  · intros
    simp only [cs,alt,map_smul,ContinuousLinearMap.smul_apply,Complex.real_smul]
    ring
  all_goals
    intros
    simp only [cs,alt,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
    ring

theorem triAlt_psi (F : Form d) (L : Vec → ℝ) (v : Vec) : TriAlt (psiTerm F L v) := by
  constructor
  · intros
    simp only [psiTerm,alt,torsion,map_add,ContinuousLinearMap.add_apply]
    ring
  · intros
    simp only [psiTerm,alt,torsion,map_smul,ContinuousLinearMap.smul_apply,
      Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  all_goals
    intros
    simp only [psiTerm,alt,torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
    ring

theorem triAlt_xi (F : Form d) (L : Vec → ℝ) (a b : One Vec) (v : Vec) :
    TriAlt (xi F L a b v) := by
  have hp := triAlt_psi F L v
  constructor
  · intros
    simp only [xi,(triAlt_cs _ _ v).add,hp.add]
    ring
  · intros
    simp only [xi,(triAlt_cs _ _ v).smul,hp.smul]
    ring
  · intro p q r
    simp only [xi,(triAlt_cs _ _ v).swap12 p q r,hp.swap12 p q r]
    ring
  · intro p q r
    simp only [xi,(triAlt_cs _ _ v).swap23 p q r,hp.swap23 p q r]
    ring

theorem TriAlt.flux_alt {X : Vec → Vec → Vec → Vec → ℂ} {v : Vec}
    (h : TriAlt (X v)) (f : Vec → ℝ) : TopAlt (flux f X v) := by
  constructor
  · intros
    simp only [flux,h.add,map_add,Complex.ofReal_add]
    ring
  · intros
    simp only [flux,h.smul,map_smul,smul_eq_mul,Complex.ofReal_mul]
    ring
  · intro p q r s
    simp only [flux,h.swap12 p q]
    ring
  · intro p q r s
    simp only [flux,h.swap12 q r,h.swap23 p q r]
    ring
  · intro p q r s
    simp only [flux,h.swap23 p r s,h.swap23 q r s]
    ring

theorem topAlt_flux (F : Form d) (L : Vec → ℝ) (a b : One Vec) (f : Vec → ℝ) (v : Vec) :
    TopAlt (flux f (xi F L a b) v) := (triAlt_xi F L a b v).flux_alt f

theorem contract_rescale (T U : Vec → Vec → Vec → Vec → ℂ) (hu : TopAlt U)
    {c : ℂ} {v : Vec} (h : ∀ p q r s, U (c • p) (c • q) (c • r) (c • s) = T p q r s) :
    contract (c • v) U = contract v T := by
  have hs (i j : Fin 3) :
      (sample T i j).re = ‖c‖^2 * (‖c‖^2 * (sample U i j).re) := by
    unfold sample
    rw [← h,smul_comm c Complex.I (eps i),smul_comm c Complex.I (eps j),
      hu.scale,hu.pairs,hu.scale,hu.pairs (eps j),Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  simp only [contract,hs,← Finset.mul_sum,weight_smul]
  ring

end Levi.CP2.Bundle
