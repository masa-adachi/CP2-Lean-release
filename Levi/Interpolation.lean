import Levi.Ratio
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-!
# A dense two-coordinate projection of the punctured cone

A nonempty set carrying nonconstant disc germs is infinite. On any
infinite projective set at least one affine coordinate takes infinitely
many distinct values. Scaling the homogeneous representatives yields
infinitely many points in every nonzero vertical slice of a suitable
projection. Two uses of univariate polynomial interpolation then give
Zariski density in the plane.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology

variable {K : Set P}

theorem HasDiscs.infinite (hK : HasDiscs K) (hne : K.Nonempty) : K.Infinite := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨v,hv,he,ha,hin,hnc⟩ := hK p hp
  intro hf
  apply hnc
  let S : Set Mat := Subtype.val '' K
  have hs : S.Finite := hf.image _
  have hc : ContinuousAt (proj ∘ v) 0 := (continuousAt_proj hv).comp ha.continuousAt
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), proj (v z) ∉ S \ {proj (v 0)} :=
    hc.preimage_mem_nhds (hs.diff.isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [hin,ht] with z hz hn
  obtain ⟨hu,hp'⟩ := hz
  refine ⟨hu, Eq.trans (Subtype.ext ?_) he⟩
  by_contra h
  exact hn ⟨⟨mk (v z) hu,hp',rfl⟩,h⟩

/-- Possible j-th coordinates in the affine slice determined by xᵢ = 1. -/
def sliceValues (K : Set P) (i j : Fin 3) : Set ℂ :=
  {t | ∃ v ∈ cone K, v i = 1 ∧ v j = t}

theorem infinite_slice (h : K.Infinite) :
    ∃ i j : Fin 3, i ≠ j ∧ (sliceValues K i j).Infinite := by
  by_contra hn
  have hf (i j : Fin 3) : (sliceValues K i j).Finite := by
    by_cases he : i = j
    · subst j
      apply (finite_singleton (1 : ℂ)).subset
      rintro _ ⟨_,_,h₁,rfl⟩
      exact h₁
    · exact by_contra fun hi => hn ⟨i,j,he,hi⟩
  have hall : (⋃ i, proj '' (univ.pi (sliceValues K i))).Finite :=
    finite_iUnion fun i => (Set.Finite.pi (hf i)).image _
  apply h
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply hall.subset
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  obtain ⟨i,hi⟩ := nonzero_coord hv
  let w := (v i)⁻¹ • v
  have hw : w ∈ cone K := cone_smul ⟨hv,hp⟩ (inv_ne_zero hi)
  have hw' : w i = 1 := by simp [w, hi]
  exact mem_iUnion.mpr ⟨i,w,fun j _ => ⟨w,hw,hw',rfl⟩,proj_smul _ (inv_ne_zero hi)⟩

open MvPolynomial

private theorem along_polynomial (H : MvPolynomial (Fin 2) ℂ)
    (p : Fin 2 → Polynomial ℂ) :
    ∃ q : Polynomial ℂ, ∀ x : ℂ, q.eval x = eval (fun k => (p k).eval x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun _ => by simp⟩
  | add F G hf hg =>
    obtain ⟨q,hq⟩ := hf
    obtain ⟨r,hr⟩ := hg
    exact ⟨q+r,fun x => by simp [hq,hr]⟩
  | mul_X F i hf =>
    obtain ⟨q,hq⟩ := hf
    exact ⟨q*p i,fun x => by simp [hq]⟩

private theorem interpolate (H : MvPolynomial (Fin 2) ℂ)
    (p : Fin 2 → Polynomial ℂ) {T : Set ℂ} (ht : T.Infinite)
    (h : ∀ x ∈ T, eval (fun k => (p k).eval x) H = 0) :
    ∀ x : ℂ, eval (fun k => (p k).eval x) H = 0 := by
  obtain ⟨q,hq⟩ := along_polynomial H p
  have hz : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (ht.mono fun x hx => (hq x).trans (h x hx))
  intro x
  rw [← hq, hz, Polynomial.eval_zero]

/-- No nonzero bivariate polynomial vanishes identically on the indicated
projection of the cone. This requires no smoothness of K. -/
theorem dense_projection_of_infinite (h : K.Infinite) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ H : MvPolynomial (Fin 2) ℂ,
      (∀ v ∈ cone K, eval ![v i, v j] H = 0) → H = 0 := by
  obtain ⟨i,j,hij,hr⟩ := infinite_slice h
  refine ⟨i,j,hij,fun H hH => ?_⟩
  have hline (a : ℂ) (ha : a ≠ 0) (b : ℂ) : eval ![a,b] H = 0 := by
    let p : Fin 2 → Polynomial ℂ := ![Polynomial.C a, Polynomial.X]
    have ep (x : ℂ) : (fun k => (p k).eval x) = ![a,x] := by
      funext k
      fin_cases k <;> simp [p]
    rw [← ep]
    refine interpolate H p (hr.image (mul_right_injective₀ ha).injOn) ?_ b
    rintro _ ⟨_, ⟨v,hv,hi,rfl⟩, rfl⟩
    rw [ep]
    simpa only [Pi.smul_apply, smul_eq_mul, hi, mul_one] using hH _ (cone_smul hv ha)
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let p : Fin 2 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (x 1)]
  have ep (a : ℂ) : (fun k => (p k).eval a) = ![a,x 1] := by
    funext k
    fin_cases k <;> simp [p]
  have hm : ({0}ᶜ : Set ℂ).Infinite :=
    infinite_of_finite_compl (by simp)
  have ht := interpolate H p hm (fun a ha => by rw [ep]; exact hline a ha _) (x 0)
  rw [ep, show ![x 0,x 1] = x by funext k; fin_cases k <;> rfl] at ht
  exact ht

theorem HasDiscs.dense_projection (hK : HasDiscs K) (hne : K.Nonempty) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ H : MvPolynomial (Fin 2) ℂ,
      (∀ v ∈ cone K, eval ![v i, v j] H = 0) → H = 0 :=
  dense_projection_of_infinite (hK.infinite hne)

end Levi.CP2
