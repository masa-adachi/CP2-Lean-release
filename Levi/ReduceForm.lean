import Levi.Least
import Levi.Isolated

/-!
# Removing common factors from a projective one-form

Polynomial cancellation preserves the Euler identity even at zeros of
the common factor. The quotient cannot have degree zero: a constant
covector annihilating every radial direction vanishes identically.
-/

noncomputable section
namespace Levi.CP2.Form
open MvPolynomial
variable {d : ℕ}

private theorem quotient_radial (F : Form d) {H : Least.R} {Q : Fin 3 → Least.R}
    (hn : H ≠ 0) (he : ∀ i, F.coeff i = H * Q i) (v : Vec) :
    ∑ i, eval v (Q i) * v i = 0 := by
  have hpoly : H * (∑ i, Q i * X i) = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [Finset.mul_sum]
    simp only [map_sum,← mul_assoc,← he,F.eval_coeff,map_zero,map_mul,eval_X]
    exact F.radial w
  have h := congrArg (eval v) ((mul_eq_zero.mp hpoly).resolve_left hn)
  simpa only [map_sum,map_mul,eval_X,map_zero] using h

private theorem lower_degree (F : Form d) (hn : ∃ v, F.A v ≠ 0) (hr : ¬ F.Reduced) :
    ∃ e < d, ∃ (G : Form e) (H : Least.R), ∀ v, F.A v = eval v H • G.A v := by
  classical
  unfold Reduced at hr
  push_neg at hr
  obtain ⟨H,hdiv,hnu⟩ := hr
  choose Q he using hdiv
  have hh (j : Fin 3) (c : ℂ) (v : Vec) :
      eval (c • v) (H * Q j) = c ^ (d+1) * eval v (H * Q j) := by
    rw [← he,F.eval_coeff,F.eval_coeff,F.hom]
  obtain ⟨w,hw⟩ := hn
  obtain ⟨i,hi⟩ := nonzero_coord hw
  have hp : H * Q i ≠ 0 := by
    intro hz
    apply hi
    rw [← F.eval_coeff,he,hz,map_zero]
  have hH := left_ne_zero_of_mul hp
  obtain ⟨r,s,hrs,hhom,_⟩ := Least.homogeneous_factors hp (hh i)
  have hr : r ≠ 0 := fun h => hnu (Least.unit_of_degree_zero hH (h ▸ hhom))
  have hd : (Least.scale H).natDegree = r := by
    rw [Least.scale_monomial hhom,Polynomial.natDegree_C_mul_X_pow _ _ hH]
  have hq (j : Fin 3) (c : ℂ) (v : Vec) :
      eval (c • v) (Q j) = c ^ s * eval v (Q j) := by
    by_cases hzero : Q j = 0
    · simp [hzero]
    obtain ⟨m,n,hmn,hm,hq⟩ := Least.homogeneous_factors (mul_ne_zero hH hzero) (hh j)
    rw [Least.scale_monomial hm,Polynomial.natDegree_C_mul_X_pow _ _ hH] at hd
    rw [hq,show n = s by omega]
  have hrad := quotient_radial F hH he
  cases s with
  | zero =>
    have hconst (v : Vec) : eval v (Q i) = eval (0 : Vec) (Q i) := by
      simpa using (hq i 0 v).symm
    have hz : eval (Pi.single i 1) (Q i) = 0 := by
      simpa [Pi.single_apply] using hrad (Pi.single i 1)
    rw [hconst] at hz
    exact (hi (by rw [← F.eval_coeff,he,map_mul,hconst,hz,mul_zero])).elim
  | succ e =>
    let G : Form e := {
      A := fun v j => eval v (Q j)
      entire := fun j v => (Levi.EntirePolynomial.eval_analyticAt (Q j) v).differentiableAt
      hom := fun c v j => hq j c v
      radial := hrad }
    refine ⟨e,by omega,G,H,?_⟩
    intro v
    funext j
    rw [← F.eval_coeff,he,map_mul]
    rfl

/-- A nonzero form is a polynomial multiple of a reduced form of at most
the original degree. The factorization holds on the entire affine cone. -/
theorem exists_reduced_factor (F : Form d) (hn : ∃ v, F.A v ≠ 0) :
    ∃ e ≤ d, ∃ G : Form e, G.Reduced ∧ ∃ H : Least.R, ∀ v, F.A v = eval v H • G.A v := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hr : F.Reduced
    · exact ⟨d,le_rfl,F,hr,1,fun v => by simp⟩
    obtain ⟨m,hm,L,H,hL⟩ := lower_degree F hn hr
    have hn' : ∃ v, L.A v ≠ 0 := by
      obtain ⟨v,hv⟩ := hn
      exact ⟨v,fun hz => hv (by rw [hL,hz,smul_zero])⟩
    obtain ⟨e,he,G,hg,Q,hQ⟩ := ih m hm L hn'
    refine ⟨e,he.trans hm.le,G,hg,H * Q,fun v => ?_⟩
    rw [hL,hQ,map_mul,smul_smul]

/-- Removing all common factors preserves the projective covector at
every point where the original form is regular. -/
theorem reduce (F : Form d) (hn : ∃ v, F.A v ≠ 0) :
    ∃ (e : ℕ) (G : Form e), G.Reduced ∧
      ∀ v, F.A v ≠ 0 → G.A v ≠ 0 ∧ point (G.A v) = point (F.A v) := by
  obtain ⟨e,_,G,hg,H,hH⟩ := F.exists_reduced_factor hn
  refine ⟨e,G,hg,fun v hv => ?_⟩
  have hn' : G.A v ≠ 0 := fun hz => hv (by rw [hH,hz,smul_zero])
  have hc : eval v H ≠ 0 := fun hz => hv (by rw [hH,hz,zero_smul])
  refine ⟨hn',?_⟩
  rw [point_eq hn',point_eq hv]
  exact (mk_eq_iff hn' hv).mpr ⟨_,hc,hH v⟩

end Levi.CP2.Form
