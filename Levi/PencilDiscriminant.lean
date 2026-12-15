import Levi.PencilCount

/-!
# Finiteness of the branch parameters of the affine pencil

In the second base chart the degree drops by one on the distinguished line.
We take the Sylvester determinant of the contact polynomial p and its
derivative in the direction of the projective vector field c − w². In the
degree-d frame this derivative is (c − w²)p' + d w p. It has full degree
at the distinguished line. We choose c to keep the two polynomials coprime
there, so the determinant gives a nonzero polynomial in the base parameter.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Polynomial

variable {d : ℕ} {F : Form d}

namespace Discriminant

private abbrev Idx (d : ℕ) := Fin d ⊕ Fin d

private def mat {R : Type} [CommRing R] (d : ℕ) (p q : R[X]) :
    Matrix (Idx d) (Idx d) R :=
  Matrix.of fun i j => Sum.elim
    (fun a : Fin d => (X ^ a.val * p).coeff (finSumFinEquiv i).val)
    (fun b : Fin d => (X ^ b.val * q).coeff (finSumFinEquiv i).val) j

private theorem specialize (p q : ℂ[X][X]) (t : ℂ) :
    ((mat d p q).det).eval t =
      (mat d (p.map (evalRingHom t)) (q.map (evalRingHom t))).det := by
  change evalRingHom t _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases j <;> simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]

private def poly (x : Fin d → ℂ) : ℂ[X] := ∑ i, C (x i) * X ^ i.val

private theorem poly_degree (hd : 0 < d) (x : Fin d → ℂ) : (poly x).natDegree < d := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hd (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  omega

private theorem poly_zero {x : Fin d → ℂ} (h : poly x = 0) (i : Fin d) : x i = 0 := by
  have he := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simpa [poly,finset_sum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] using he

private def comb (p q : ℂ[X]) (x : Idx d → ℂ) :=
  poly (x ∘ Sum.inl) * p + poly (x ∘ Sum.inr) * q

private theorem coeff_comb (p q : ℂ[X]) (x : Idx d → ℂ) (i : Idx d) :
    (comb p q x).coeff (finSumFinEquiv i).val = (mat d p q).mulVec x i := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [comb,poly,Finset.sum_mul,mul_assoc,coeff_add,finset_sum_coeff,coeff_C_mul,
    Function.comp_apply,mat,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_comm (x _)]

private theorem comb_eq (hd : 0 < d) {p q r : ℂ[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hr : r.natDegree < d + d)
    {x : Idx d → ℂ} (h : (mat d p q).mulVec x =
      fun i => r.coeff (finSumFinEquiv i).val) :
    comb p q x = r := by
  ext n
  by_cases hn : n < d + d
  · obtain ⟨i,hi⟩ := finSumFinEquiv.surjective (⟨n,hn⟩ : Fin (d+d))
    have he := (coeff_comb p q x i).trans (congrFun h i)
    rwa [hi] at he
  have hc : (comb p q x).natDegree < d+d := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_lt_of_le (poly_degree hd _) hp)
    · exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_of_lt_of_le (poly_degree hd _) hq)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (comb p q x).natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n)]

private theorem common_root (hd : 0 < d) {p q : ℂ[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) {w : ℂ} (h : p.eval w = 0) (h' : q.eval w = 0) :
    (mat d p q).det = 0 := by
  by_contra he
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
  obtain ⟨x,hx⟩ := hs fun i => (1 : ℂ[X]).coeff (finSumFinEquiv i).val
  have hc := comb_eq hd hp hq (r := 1) (by rw [natDegree_one]; omega) hx
  have hv := congrArg (eval w) hc
  simp [comb,h,h'] at hv

private theorem nonsingular {p q : ℂ[X]} (hp : p.natDegree + 1 = d)
    (hp' : p ≠ 0) (hq : q.natDegree = d)
    (s : Finset ℂ) (hs : s.card + 1 = d) (hr : ∀ w ∈ s, p.eval w = 0 ∧ q.eval w ≠ 0) :
    (mat d p q).det ≠ 0 := by
  have hd : 0 < d := by omega
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ x, (mat d p q).mulVec x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (this (x - y) (by rw [Matrix.mulVec_sub,he,sub_self]))
  intro x hx
  have hc := comb_eq hd (p := p) (q := q) (r := 0) (by omega) (by omega)
    (by rw [natDegree_zero]; omega) (x := x) (by simp [hx, Pi.zero_def])
  let a := poly (x ∘ Sum.inl)
  let b := poly (x ∘ Sum.inr)
  change a * p + b * q = 0 at hc
  have hb : b = 0 := by
    by_contra hne
    have hq' : q ≠ 0 := fun he => by rw [he,natDegree_zero] at hq; omega
    have he := congrArg natDegree (eq_neg_of_add_eq_zero_left (show b * q + a * p = 0 by
      rw [add_comm,hc]))
    rw [natDegree_mul hne hq',natDegree_neg,hq] at he
    have ha : a.natDegree < d := poly_degree hd _
    have hm : (a * p).natDegree ≤ a.natDegree + p.natDegree := natDegree_mul_le
    apply hne
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero b
      (Subtype.val_injective (p := fun w => w ∈ s)) ?_ (by rw [Fintype.card_coe]; omega)
    intro i
    obtain ⟨h₁,h₂⟩ := hr i.1 i.2
    have hv := congrArg (eval i.1) hc
    simpa [h₁,h₂] using hv
  have ha : a = 0 := by simpa [hb,hp'] using hc
  funext i
  cases i with
  | inl i => exact poly_zero ha i
  | inr i => exact poly_zero hb i

private def tilt {R : Type} [CommRing R] (d : ℕ) (c : R) (p : R[X]) :=
  X * (C (d : R) * p - X * derivative p) + C c * derivative p

private theorem tilt_map (d : ℕ) (c : ℂ) (p : ℂ[X][X]) (t : ℂ) :
    (tilt d (C c) p).map (evalRingHom t) = tilt d c (p.map (evalRingHom t)) := by
  simp only [tilt,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_natCast,← derivative_map,_root_.map_natCast]
  rw [show (evalRingHom t) (C c) = c from eval_C]

private theorem euler (d : ℕ) (p : ℂ[X]) (n : ℕ) :
    (C (d : ℂ) * p - X * derivative p).coeff n = (d - (n : ℂ)) * p.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

private theorem tilt_bound (c : ℂ) {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    (tilt d c p).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | n) hn
  · omega
  rw [tilt,coeff_add,coeff_X_mul,euler,coeff_C_mul,coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1+1 by omega)]
  by_cases he : n = d
  · simp [he]
  simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < n by omega)]

private theorem tilt_degree (c : ℂ) {p : ℂ[X]} (hp : p.natDegree + 1 = d) (hn : p ≠ 0) :
    (tilt d c p).natDegree = d := by
  apply le_antisymm (tilt_bound c (by omega))
  apply le_natDegree_of_ne_zero
  rw [← hp,tilt,coeff_add,coeff_X_mul,euler,coeff_C_mul,coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < p.natDegree+1+1 by omega)]
  simpa using leadingCoeff_ne_zero.mpr hn

private theorem tilt_eval {p : ℂ[X]} {w : ℂ} (h : p.eval w = 0) (c : ℂ) :
    (tilt d c p).eval w = (c - w ^ 2) * (derivative p).eval w := by
  simp only [tilt,eval_add,eval_mul,eval_X,eval_sub,eval_C,h]
  ring

private theorem bivariate (F : Form d) (V : ℂ × ℂ → ℝ) :
    ∃ p : ℂ[X][X], ∀ t, (p.map (evalRingHom t)).natDegree ≤ d ∧
      ∀ w, (p.map (evalRingHom t)).eval w = (finiteFamily F V).p t w := by
  obtain ⟨P,hP⟩ := Levi.EntirePolynomial.exists_eval _ (F.entire 2) (fun c v => F.hom c v 2)
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ[X][X] :=
    MvPolynomial.eval₂Hom (C.comp C) ![1,C X,X]
  have he (t w : ℂ) : ((f P).map (evalRingHom t)).eval w = (finiteFamily F V).p t w := by
    have hf : (evalRingHom w).comp ((mapRingHom (evalRingHom t)).comp f) =
        MvPolynomial.eval ![1,t,w] := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [f,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C,
          coe_mapRingHom,Polynomial.map_C,coe_evalRingHom,eval_C]
      · intro i
        simp only [f,RingHom.comp_apply,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,
          coe_mapRingHom,coe_evalRingHom]
        match i with
        | 0 => simp
        | 1 => simp
        | 2 => simp
    exact (DFunLike.congr_fun hf P).trans (hP ![1,t,w])
  refine ⟨f P, fun t => ⟨?_,he t⟩⟩
  obtain ⟨g,hg,he'⟩ := contact_polynomial F ![1,t,0] ![0,0,1]
  suffices (f P).map (evalRingHom t) = g by rwa [this]
  apply Polynomial.funext
  intro w
  rw [he,he']
  have hv : w • (![0,0,1] : Vec) + ![1,t,0] = ![1,t,w] := by
    funext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  simp [contact,hv,pairing,Fin.sum_univ_three,MetricFamily.p,finiteFamily]

private theorem finite_chart (h : AtCenter F) (V : ℂ × ℂ → ℝ)
    (hs : ∀ z, (finiteFamily F V).p 0 z = 0 → deriv ((finiteFamily F V).p 0) z ≠ 0) :
    {t | ∃ z, (finiteFamily F V).p t z = 0 ∧ deriv ((finiteFamily F V).p t) z = 0}.Finite := by
  classical
  obtain ⟨p,hp⟩ := bivariate F V
  let f (t : ℂ) := p.map (evalRingHom t)
  have he (t : ℂ) : (finiteFamily F V).p t = fun z => (f t).eval z :=
    (funext (hp t).2).symm
  obtain ⟨s,hcard,hroots⟩ := h.exact_finite_roots V hs
  obtain ⟨c,hc⟩ := (s.image fun z => z ^ 2).exists_not_mem
  let D := (mat d p (tilt d (C c) p)).det
  have hD (t : ℂ) : D.eval t = (mat d (f t) (tilt d c (f t))).det := by
    unfold D
    rw [specialize,tilt_map]
  have hn : D ≠ 0 := by
    suffices D.eval 0 ≠ 0 from fun h₀ => this (by rw [h₀,eval_zero])
    obtain ⟨g,hn,hdeg,hg⟩ := h.finite_degree V
    have hfg : f 0 = g := Polynomial.funext fun z => ((hp 0).2 z).trans (hg z).symm
    rw [hD,hfg]
    apply nonsingular hdeg hn (tilt_degree c hdeg hn) s hcard
    intro w hw
    have hw' := (hroots w).mp hw
    have hg' : g.eval w = 0 := (hg w).trans hw'
    refine ⟨hg',?_⟩
    rw [tilt_eval hg']
    apply mul_ne_zero
    · exact sub_ne_zero.mpr fun h' => hc (Finset.mem_image.mpr ⟨w,hw,h'.symm⟩)
    · have hd := hs w hw'
      rw [he,hfg,Polynomial.deriv] at hd
      exact hd
  refine (finite_setOf_isRoot hn).subset ?_
  rintro t ⟨w,hw,hd⟩
  rw [he] at hw
  rw [he,Polynomial.deriv] at hd
  rw [Set.mem_setOf_eq,IsRoot,hD]
  apply common_root (by omega) (hp t).1 (tilt_bound c (hp t).1) hw
  rw [tilt_eval hw,hd,mul_zero]

private theorem switch_multiple (h : AtCenter F) (U V : ℂ × ℂ → ℝ) {t w : ℂ} (ht : t ≠ 0)
    (hw : (affineFamily F U).p t w = 0) (hd : deriv ((affineFamily F U).p t) w = 0) :
    ∃ z, (finiteFamily F V).p t⁻¹ z = 0 ∧ deriv ((finiteFamily F V).p t⁻¹) z = 0 := by
  have he : (finiteFamily F V).p t⁻¹ =
      fun z => (t⁻¹)^(d+1) * (affineFamily F U).p t (t*z) := by
    funext z
    have hv : t⁻¹ • (![t,1,t*z] : Vec) = ![1,t⁻¹,z] := by
      funext i
      match i with
      | 0 => simp [ht]
      | 1 => simp
      | 2 => simp [inv_mul_cancel_left₀ ht]
    exact (congrArg (fun x => F.A x 2) hv.symm).trans (F.hom t⁻¹ _ 2)
  obtain ⟨g,_,_,hg⟩ := h.affine_degree U t
  have hdiff : DifferentiableAt ℂ ((affineFamily F U).p t) w := by
    rw [← (show (fun z => g.eval z) = (affineFamily F U).p t from funext hg)]
    exact (g.hasDerivAt w).differentiableAt
  have h₀ : HasDerivAt ((affineFamily F U).p t) 0 (t * (t⁻¹ * w)) := by
    rw [mul_inv_cancel_left₀ ht,← hd]
    exact hdiff.hasDerivAt
  refine ⟨t⁻¹ * w,?_,?_⟩
  · simp only [he,mul_inv_cancel_left₀ ht,hw,mul_zero]
  · have H := (h₀.comp (t⁻¹ * w) ((hasDerivAt_id' _).const_mul t)).const_mul ((t⁻¹)^(d+1))
    rw [he]
    simpa only [Function.comp_def,zero_mul,mul_zero] using H.deriv

end Discriminant

/-- The bad parameters are finite, even when a singular point of the
foliation lies on the corresponding pencil member. No metric regularity
or assumption concerning the other members is needed. -/
theorem AtCenter.finite_multiple (h : AtCenter F) (U V : ℂ × ℂ → ℝ)
    (hs : ∀ z, (finiteFamily F V).p 0 z = 0 → deriv ((finiteFamily F V).p 0) z ≠ 0) :
    {t | ∃ z, (affineFamily F U).p t z = 0 ∧ deriv ((affineFamily F U).p t) z = 0}.Finite := by
  refine (((Discriminant.finite_chart h V hs).image (fun t => t⁻¹)).insert 0).subset ?_
  rintro t ⟨w,hw,hd⟩
  by_cases ht : t = 0
  · exact Or.inl ht
  exact Or.inr ⟨t⁻¹,Discriminant.switch_multiple h U V ht hw hd,inv_inv t⟩

end Levi.ConePencil
