import Levi.ProjectiveLocus
import Levi.Bezout
import Levi.Darboux

/-!
# An algebraic equation for a hypothetical exceptional set

An irreducible polynomial vanishing on an infinite projective cone
divides all its tangential derivatives along the foliation. This supplies
a linear system along plaques for the equation and its gradient.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial
variable {d q : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}
    {G : MvPolynomial (Fin 3) ℂ}

/-- The Darboux identities are consequences of invariance of K alone.
No hypothesis about G away from K other than irreducibility and homogeneity. -/
theorem Presents.darboux_of_irreducible (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hir : Irreducible G)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G)
    (hz : ∀ v ∈ cone K, eval v G = 0) :
    Darboux F (fun v => eval v G) := by
  let g := fun v : Vec => eval v G
  have ha : ∀ v, AnalyticAt ℂ g v := Levi.EntirePolynomial.eval_analyticAt G
  intro i j
  let X := fun v : Vec => F.A v i * grad g v j - F.A v j * grad g v i
  have hd : Differentiable ℂ X :=
    ((F.entire i).mul (differentiable_pi.mp (grad_diff ha) j)).sub
      ((F.entire j).mul (differentiable_pi.mp (grad_diff ha) i))
  have hx (c : ℂ) (v : Vec) : X (c • v) = c ^ (d+1+q) * X v := by
    simp only [X, F.hom, grad_hom ha hom, Pi.smul_apply, smul_eq_mul, pow_add]
    ring
  obtain ⟨H,hH⟩ := Levi.EntirePolynomial.exists_eval X hd hx
  have hH0 (v : Vec) (hv : v ∈ cone K) : eval v H = 0 := by
    obtain ⟨a,he⟩ := (h.proportional hK ha hz v hv).2
    simp only [hH, X, he, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨J,hJ⟩ := (h.discs hK).principal hK.nonempty hir hz hH0
  refine ⟨fun v => eval v J, Levi.EntirePolynomial.eval_analyticAt J, ?_⟩
  intro v
  change X v = _
  rw [← hH, hJ, map_mul, mul_comm]

/-- An irreducible least-degree equation yields an equation of strictly
smaller degree, namely a nonzero partial derivative. -/
theorem Presents.descend (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hir : Irreducible G)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G)
    (hz : ∀ v ∈ cone K, eval v G = 0) :
    ∃ f : Vec → ℂ, Differentiable ℂ f ∧
      (∀ (c : ℂ) v, f (c • v) = c ^ q * f v) ∧
      (∀ v ∈ cone K, f v = 0) ∧ ∃ w, f w ≠ 0 := by
  let g : Vec → ℂ := fun v => eval v G
  have ha : ∀ v, AnalyticAt ℂ g v := Levi.EntirePolynomial.eval_analyticAt G
  have hn : ∃ v, g v ≠ 0 := by
    by_contra! he
    exact hir.ne_zero (MvPolynomial.funext (fun v => (he v).trans (map_zero (eval v)).symm))
  have hs := h.darboux_saturated ha hom (h.darboux_of_irreducible hK.toRegularCompact hir hom hz)
  rw [critical_locus ha hom] at hs
  have hg := h.all_critical hK ha hom hn hz hs
  obtain ⟨v,hv⟩ := hn
  have hne : grad g v ≠ 0 := by
    intro he
    have hu := grad_euler ha hom v
    rw [he] at hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hu
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv hu.symm
  obtain ⟨j,hj⟩ := nonzero_coord hne
  refine ⟨fun w => grad g w j,differentiable_pi.mp (grad_diff ha) j,
    fun c w => congrFun (grad_hom ha hom c w) j,fun w hw => congrFun (hg w hw) j,v,hj⟩

end Levi.CP2
