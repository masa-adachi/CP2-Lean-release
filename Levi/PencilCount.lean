import Levi.PencilDivisor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Counting finite contacts on the exceptional pencil member

The change of variables at infinity reverses the full degree-d polynomial.
The vanished leading term and nonzero next coefficient come from the
simple contact at the center.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set
variable {d : ℕ} {F : Form d}

open Polynomial in
private theorem reciprocal_eval {p : Polynomial ℂ} (hp : p.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (reflect d p).eval z = z ^ d * p.eval z⁻¹ := by
  letI : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (z⁻¹) d p hp
  rw [invOf_eq_inv,inv_inv] at h
  change (reflect d p).eval z * z⁻¹ ^ d = p.eval z⁻¹ at h
  rw [← h,← mul_assoc,mul_comm (z^d),mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one]

open Polynomial in
private theorem opposite_chart {p : Polynomial ℂ} {g : ℂ → ℂ}
    (hp : p.natDegree ≤ d) (hg : Continuous g)
    (he : ∀ z ≠ 0, g z = -z^d * p.eval z⁻¹) :
    g = fun z => (-(reflect d p)).eval z := by
  apply Continuous.ext_on (dense_compl_singleton (0:ℂ)) hg (-(reflect d p)).continuous
  intro z hz
  change g z = (-(reflect d p)).eval z
  rw [he z hz,eval_neg,reciprocal_eval hp hz,neg_mul]

open Polynomial in
private theorem degree_of_simple_infinity {p : Polynomial ℂ} {g : ℂ → ℂ}
    (hp : p.natDegree ≤ d) (hg : Continuous g) (hg₀ : g 0 = 0)
    (hd : deriv g 0 ≠ 0) (he : ∀ z ≠ 0, g z = -z^d * p.eval z⁻¹) :
    p ≠ 0 ∧ p.natDegree + 1 = d := by
  have he' := opposite_chart hp hg he
  rw [he'] at hd hg₀
  rw [Polynomial.deriv] at hd
  have h₀ : p.coeff d = 0 := by
    simpa [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le d)] using hg₀
  have h₁ : p.coeff (revAt d 1) ≠ 0 := by
    simpa [← coeff_zero_eq_eval_zero,coeff_derivative,coeff_reflect] using hd
  have hn : p ≠ 0 := by
    intro hz
    exact h₁ (by rw [hz,coeff_zero])
  have hlt : p.natDegree < d := hp.lt_of_ne fun h =>
    leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,h,h₀])
  rw [revAt_le (by omega : 1 ≤ d)] at h₁
  have hl := le_natDegree_of_ne_zero h₁
  exact ⟨hn,by omega⟩

open Polynomial in
private theorem finite_roots_card {p : Polynomial ℂ} (hp : p ≠ 0)
    (hs : ∀ z, p.eval z = 0 → deriv (fun x => p.eval x) z ≠ 0) :
    p.roots.toFinset.card = p.natDegree := by
  have hn : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨hr,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp h
    apply hs z hr
    rw [Polynomial.deriv]
    exact hd
  rw [Multiset.toFinset_card_of_nodup hn,natDegree_eq_card_roots (IsAlgClosed.splits p),Polynomial.map_id]

theorem finite_contact_zero (F : Form d) (V : ℂ × ℂ → ℝ) (z : ℂ) :
    (finiteFamily F V).p 0 z = contact F ![1,0,0] ![0,0,1] z := by
  have he : z • (![0,0,1] : Vec) + ![1,0,0] = ![1,0,z] := by
    funext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  simp [contact,he,pairing,Fin.sum_univ_three,MetricFamily.p,finiteFamily]

/-- Exactly one unit of degree is lost in the affine chart of the exceptional
line. The missing contact at the pencil center has multiplicity one. -/
theorem AtCenter.finite_degree (h : AtCenter F) (V : ℂ × ℂ → ℝ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree + 1 = d ∧
      ∀ z, p.eval z = (finiteFamily F V).p 0 z := by
  let x : Vec := ![1,0,0]
  let y : Vec := ![0,0,1]
  obtain ⟨p,hp,he⟩ := contact_polynomial F x y
  have h₀ : contact F y x 0 = 0 := by
    have ht : F.A ![0,0,1] 0 = 0 := h.tangent
    simp [x,y,contact,pairing,Fin.sum_univ_three,ht]
  have hd : deriv (contact F y x) 0 ≠ 0 := by
    have hr : DifferentiableAt ℂ (fun z : ℂ × ℂ => ![z.1,z.2,(1:ℂ)]) 0 := by
      apply differentiableAt_pi.mpr
      intro j
      match j with
      | 0 => exact differentiableAt_fst
      | 1 => exact differentiableAt_snd
      | 2 => exact differentiableAt_const _
    have hf : DifferentiableAt ℂ (centerA F.A) 0 := (F.entire 0 _).comp _ hr
    have hd : HasDerivAt (fun z : ℂ => ((z,0) : ℂ × ℂ)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have he' : centerA F.A ∘ (fun z : ℂ => (z,(0:ℂ))) = contact F y x := by
      funext z
      have hv : z • x + y = ![z,0,1] := by
        funext i
        match i with
        | 0 => simp [x,y]
        | 1 => simp [x,y]
        | 2 => simp [x,y]
      rw [contact,hv]
      simp [pairing,Fin.sum_univ_three,x,centerA]
    rw [← he',(hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl).deriv]
    exact h.simple
  obtain ⟨hne,hdeg⟩ := degree_of_simple_infinity hp (contact_diff F y x).continuous h₀ hd
    (fun z hz => by rw [he,contact_transition F y x hz])
  exact ⟨p,hne,hdeg,fun z => (he z).trans (finite_contact_zero F V z).symm⟩

theorem AtCenter.exact_finite_roots (h : AtCenter F) (V : ℂ × ℂ → ℝ)
    (hs : ∀ z, (finiteFamily F V).p 0 z = 0 → deriv ((finiteFamily F V).p 0) z ≠ 0) :
    ∃ s : Finset ℂ, s.card + 1 = d ∧ ∀ z, z ∈ s ↔ (finiteFamily F V).p 0 z = 0 := by
  obtain ⟨p,hne,hdeg,he⟩ := h.finite_degree V
  refine ⟨p.roots.toFinset,(congrArg (· + 1) (finite_roots_card hne ?_)).trans hdeg,?_⟩
  · rw [show (fun x => p.eval x) = (finiteFamily F V).p 0 from funext he]
    exact fun z hz => hs z ((he z).symm.trans hz)
  · intro z
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hne,Polynomial.IsRoot,he]

/-- On every line other than the exceptional member, the affine chart
contains the full degree-`d` divisor. This does not require simplicity. -/
theorem AtCenter.affine_degree (h : AtCenter F) (V : ℂ × ℂ → ℝ) (t : ℂ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree = d ∧
      ∀ z, p.eval z = (affineFamily F V).p t z := by
  let x : Vec := ![t,1,0]
  let y : Vec := ![0,0,1]
  obtain ⟨p,hp,he⟩ := contact_polynomial F x y
  have h₀ : contact F y x 0 ≠ 0 := by
    have ht : F.A ![0,0,1] 0 = 0 := h.tangent
    have hr : F.A ![0,0,1] 1 ≠ 0 := h.regular
    simpa [x,y,contact,pairing,Fin.sum_univ_three,ht] using hr
  have he' := opposite_chart hp (contact_diff F y x).continuous
    (fun z hz => by rw [he,contact_transition F y x hz])
  have htop : p.coeff d ≠ 0 := by
    rw [he'] at h₀
    simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le d)] using h₀
  have hn : p ≠ 0 := by
    intro hz
    exact htop (by rw [hz,Polynomial.coeff_zero])
  exact ⟨p,hn,le_antisymm hp (Polynomial.le_natDegree_of_ne_zero htop),
    fun z => (he z).trans (affine_contact F V t z).symm⟩

/-- On a regular affine fiber each of the `d` roots occurs exactly once. -/
theorem AtCenter.exact_affine_roots (h : AtCenter F) (V : ℂ × ℂ → ℝ) (t : ℂ)
    (hs : ∀ z, (affineFamily F V).p t z = 0 → deriv ((affineFamily F V).p t) z ≠ 0) :
    ∃ s : Finset ℂ, s.card = d ∧ ∀ z, z ∈ s ↔ (affineFamily F V).p t z = 0 := by
  obtain ⟨p,hne,hdeg,he⟩ := h.affine_degree V t
  refine ⟨p.roots.toFinset,(finite_roots_card hne ?_).trans hdeg,?_⟩
  · rw [show (fun x => p.eval x) = (affineFamily F V).p t from funext he]
    exact fun z hz => hs z ((he z).symm.trans hz)
  · intro z
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hne,Polynomial.IsRoot,he]

end Levi.ConePencil
