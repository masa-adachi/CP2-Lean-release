import Levi.GermDarboux
import Levi.CountableCover

/-!
# A local real algebraic criterion for a global invariant curve

One nonempty open part of any leaf suffices. The covering equations
may vary in degree and need only hold pointwise as a countable family.
Once invariance has been deduced, the closure conclusion holds for
every regular leaf, without any covering assumption on the other leaves.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial
variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d}
    {U K : Set P} {p : P}

/-- Conjugating coefficients conjugates the value on conjugate coordinates. -/
private theorem eval_conjugate (G : MvPolynomial (Fin 3) ℂ) (y : Vec) :
    eval y (MvPolynomial.map (starRingEnd ℂ) G) = star (eval (star y) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => rw [map_add,map_add,map_add,star_add,hg,hh]
  | mul_X g j h =>
    rw [map_mul,map_mul,map_mul,star_mul,h]
    simp [mul_comm]

/-- The squared modulus of one homogeneous equation gives a countable
cover with a single repeated real equation. -/
theorem countableRealCover_of_not_dense (hn : ¬ DenseCone K) : CountableRealCover K := by
  unfold DenseCone at hn
  push_neg at hn
  obtain ⟨q,f,hf,hom,hz,w,hw⟩ := hn
  obtain ⟨G,hG⟩ := EntirePolynomial.exists_eval f hf hom
  let H : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
    rename Sum.inl G * rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) G)
  have he (x y : Vec) :
      eval (Sum.elim x y) H = f x * star (f (star y)) := by
    unfold H
    rw [map_mul,eval_rename,eval_rename]
    change eval x G * eval y (MvPolynomial.map (starRingEnd ℂ) G) = _
    rw [eval_conjugate,hG,hG]
  have diag (x : Vec) : eval (Sum.elim x (star x)) H = f x * star (f x) := by
    rw [he,star_star]
  have hhom (c : ℂ) (x y : Vec) : eval (Sum.elim (c • x) y) H =
      c ^ (q+1) * eval (Sum.elim x y) H := by
    rw [he,hom,he,mul_assoc]
  have hr (x : Vec) : (eval (Sum.elim x (star x)) H).im = 0 := by
    rw [diag,Complex.star_def,Complex.mul_conj,Complex.ofReal_im]
  have hne : H ≠ 0 := by
    intro h
    apply mul_ne_zero hw (star_ne_zero.mpr hw)
    rw [← diag,h,map_zero]
  refine ⟨fun _ => ⟨q,H,hhom,hr,hne⟩,fun x hx => ⟨0,?_⟩⟩
  change eval _ H = 0
  rw [diag,hz _ hx,zero_mul]

/-- A countable family of equations covering a single nonconstant tangent
disc germ forces the existence of an invariant algebraic curve. -/
theorem Presents.invariant_of_countable_germ (h : Presents F B)
    {v : ℂ → Vec} (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0))
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, F.A (v z) j * deriv v z j) = 0)
    (E : ℕ → RealEquation)
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ i, eval (Sum.elim (v z) (star (v z))) (E i).G = 0) :
    HasInvariantCurve B := by
  obtain ⟨i,hi⟩ := baire_disc v ha (fun j => (E j).G) hc
  refine Classical.byContradiction fun hno => (E i).ne ?_
  apply real_dense_germ ha _ _ _ (E i).hom (E i).real hi
  intro q f hf hom hz w
  exact by_contra fun hw => hno (h.curve_of_germ ha hv hnc ht f hf hom ⟨w,hw⟩ hz)

/-- No condition is imposed on the closure of the chosen leaf. -/
theorem Presents.invariant_of_local_cover (h : Presents F B)
    (ho : IsOpen U) (hne : (B.atlas.leaf p ∩ U).Nonempty)
    (hc : CountableRealCover (B.atlas.leaf p ∩ U)) : HasInvariantCurve B := by
  obtain ⟨x,hx,hU⟩ := hne
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨v,ha,hv,he,hin,hd⟩ := h.typical_leaf_at hno (B.atlas.regular_of_leaf hx)
  rw [B.atlas.leaf_eq hx] at hin
  exact no_cover_at_germ ha hv he hin hd (ho.mem_nhds hU) hc

/-- The local criterion is also necessary in a reduced presentation. -/
theorem Presents.invariant_iff_local_cover (h : Presents F B) (hr : F.Reduced) :
    HasInvariantCurve B ↔ ∃ (p : P) (U : Set P), IsOpen U ∧
      (B.atlas.leaf p ∩ U).Nonempty ∧ CountableRealCover (B.atlas.leaf p ∩ U) := by
  constructor
  · intro he
    obtain ⟨x,hx,hno⟩ := (h.invariant_iff_leaf hr).mp he
    refine ⟨x,univ,isOpen_univ,⟨x,B.atlas.self_leaf hx,mem_univ _⟩,?_⟩
    rw [inter_univ]
    exact countableRealCover_of_not_dense hno
  · rintro ⟨x,V,ho,hne,hc⟩
    exact h.invariant_of_local_cover ho hne hc

/-- An open piece of one leaf controls the closures of all regular leaves. -/
theorem Presents.closures_of_local_cover (h : Presents F B)
    (ho : IsOpen U) (hne : (B.atlas.leaf p ∩ U).Nonempty)
    (hc : CountableRealCover (B.atlas.leaf p ∩ U)) :
    ∀ x, B.atlas.regular x → (closure (B.atlas.leaf x) ∩ B.atlas.singular).Nonempty :=
  h.closure_of_curve (h.invariant_of_local_cover ho hne hc)

end Levi.CP2
