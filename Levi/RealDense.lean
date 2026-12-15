import Levi.AlgebraicObstruction
import Levi.Polarization

/-!
# Hermitian equations on compact regular saturated sets

A homogeneous holomorphic equation holding on a germ of a plaque
continues along the leaf. For a minimal set the leaf is dense, so the
equation vanishes everywhere by the projective algebraic obstruction.
Polarization along a plaque and a second use of density give the same
conclusion for Hermitian kernels vanishing on the diagonal.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial

variable {I : Type*} {B : Boxes P I} {K : Set P} {q d : ℕ} {F : Form d}
    {p : P} {i : I} {H : Vec → Vec → ℂ}

/-- Continue a single plaque germ through overlaps and take the closure
of the resulting leaf inside the minimal set. -/
theorem LiftedBoxes.locus_of_plaque_germ (h : LiftedBoxes B)
    (hK : B.atlas.Exceptional K) {G : Least.R}
    (hom : ∀ (c : ℂ) w, eval (c • w) G = c ^ q * eval w G)
    (hp : p ∈ K) (hi : p ∈ (B.e i).source)
    (hlocal : ∀ᶠ y in 𝓝 p, y ∈ (B.e i).source → B.t i y = B.t i p → y ∈ Least.locus G) :
    K ⊆ Least.locus G := by
  let U := {x | ∃ j, x ∈ (B.e j).source ∧
    ∀ᶠ y in 𝓝 x, y ∈ (B.e j).source → B.t j y = B.t j x → y ∈ Least.locus G}
  have hu : U ⊆ Least.locus G := by
    rintro x ⟨j,hj,hx⟩
    exact hx.self_of_nhds hj rfl
  have hs : B.atlas.Saturated U := by
    apply B.atlas.saturated_of_step
    rintro x y ⟨j,hj,hx⟩ ⟨k,hk,hy,he⟩
    obtain ⟨W,ho,hw,hsub,hc⟩ := B.atlas.compatible k j x hk hj
    have hx' : ∀ᶠ z in 𝓝 x, z ∈ (B.e k).source → B.t k z = B.t k x →
        z ∈ Least.locus G := by
      filter_upwards [hx,ho.mem_nhds hw] with z hz hzw
      exact fun _ heq => hz (hsub hzw).2 (hc z hzw heq)
    refine ⟨k,hy,Eventually.of_forall ?_⟩
    intro z hz hez
    exact Least.plaque_in_locus h hom hk hz (he.trans hez.symm) hx'
  rw [← B.atlas.closure_leaf_eq hK hp]
  exact closure_minimal (fun _ hm => hu (hs ⟨i,hi,hlocal⟩ hm)) (Least.closed_locus G)

/-- A nontrivial homogeneous equation cannot contain even a single
plaque germ of an exceptional minimal set. -/
theorem Presents.dense_plaque (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hp : p ∈ K) (hi : p ∈ (B.e i).source)
    (f : Vec → ℂ) (hf : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z,(B.e i p).2) ∈ zeros f) :
    ∀ w, f w = 0 := by
  obtain ⟨G,hG⟩ := EntirePolynomial.exists_eval f hf hom
  have hhom (c : ℂ) (w : Vec) : eval (c • w) G = c ^ (q+1) * eval w G := by
    rw [hG,hom,hG]
  have hsub : K ⊆ Least.locus G := by
    apply h.hol.locus_of_plaque_germ hK hhom hp hi
    have ht : Tendsto (fun y => (B.e i y).1 - (B.e i p).1) (𝓝 p) (𝓝 0) := by
      simpa only [sub_self] using
        (((B.e i).continuousAt hi).fst.tendsto.sub_const (B.e i p).1)
    filter_upwards [ht.eventually hz] with y hy hys hye
    have he : (B.e i p).2 = (B.e i y).2 := hye.symm
    rw [add_sub_cancel,he,Prod.mk.eta,(B.e i).left_inv hys] at hy
    obtain ⟨w,hw,rfl,hw0⟩ := hy
    exact (Least.mk_locus hhom hw).mpr ((hG _).trans hw0)
  apply h.dense_cone hK.toRegularCompact q f hf hom
  rintro w ⟨hw,hwK⟩
  exact (hG w).symm.trans ((Least.mk_locus hhom hw).mp (hsub hwK))

/-- On an exceptional minimal set, a homogeneous Hermitian kernel is
determined by its diagonal on the cone. -/
theorem Presents.real_dense (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hp : Polarizable H)
    (hom : ∀ (c : ℂ) x y, H (c • x) y = c ^ (q+1) * H x y)
    (herm : ∀ x y, H x y = star (H y x))
    (diag : ∀ x ∈ cone K, H x x = 0) : ∀ x y, H x y = 0 := by
  have hd (y : Vec) : Differentiable ℂ (fun x => H x y) :=
    fun x => (hp.left y x).differentiableAt
  have all_left : ∀ y ∈ cone K, ∀ x, H x y = 0 := by
    rintro y ⟨hy,hyK⟩
    let p := CP2.mk y hy
    obtain ⟨i,hi⟩ := hK.regular hyK
    obtain ⟨v,ha,he⟩ := h.hol i p hi
    let γ := fun z : ℂ => ((B.e i p).1 + z, (B.e i p).2)
    have hz : γ 0 = B.e i p := by simp [γ]
    have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
    have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
    have hm := ht.eventually he
    obtain ⟨hv,hvp⟩ := hm.self_of_nhds
    have heq : CP2.mk (v (γ 0)) hv = p := hvp.trans (by rw [hz, (B.e i).left_inv hi])
    obtain ⟨c,_,hc⟩ := (mk_eq_iff hv hy).mp heq
    have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
      ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
    have hdiag : ∀ᶠ z in 𝓝 (0 : ℂ), H (v (γ z)) (v (γ z)) = 0 := by
      filter_upwards [hm,him] with z hzm hzt
      obtain ⟨hn,he'⟩ := hzm
      apply diag
      refine ⟨hn,?_⟩
      rw [he']
      apply hK.saturated hyK
      refine B.atlas.step_leaf ⟨i,hi,(B.e i).map_target hzt,?_⟩
      change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
      rw [(B.e i).right_inv hzt]
    have hac : AnalyticAt ℂ (v ∘ γ) 0 := AnalyticAt.comp (f := γ) (by rwa [hz]) hg
    have hpol := hp.polarize hac hdiag
    have hall : ∀ x, H x (v (γ 0)) = 0 := by
      apply h.dense_plaque hK hyK hi (fun x => H x (v (γ 0))) (hd _)
        (fun a w => hom a w _)
      filter_upwards [hm,hpol] with z hzm hzp
      obtain ⟨hn,he'⟩ := hzm
      exact ⟨_,hn,he',hzp⟩
    intro x
    rw [herm x y,hc,hom,herm (v (γ 0)) x,hall,star_zero,mul_zero,star_zero]
  intro x y
  apply h.dense_cone hK.toRegularCompact q (fun w => H w y) (hd y) (fun c w => hom c w y) _ x
  intro w hw
  change H w y = 0
  rw [herm,all_left w hw,star_zero]

/-- Extraction of a minimal subset removes the minimality hypothesis. -/
theorem Presents.real_dense_compact (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : Polarizable H)
    (hom : ∀ (c : ℂ) x y, H (c • x) y = c ^ (q+1) * H x y)
    (herm : ∀ x y, H x y = star (H y x))
    (diag : ∀ x ∈ cone K, H x x = 0) : ∀ x y, H x y = 0 := by
  obtain ⟨S,hs,hS⟩ := B.atlas.exists_exceptional hK
  exact h.real_dense hS hp hom herm (fun x hx => diag x (cone_mono hs hx))

/-- In coordinates this forces every coefficient of a real bihomogeneous
defining polynomial to be zero. Reality is required on the diagonal. -/
theorem Presents.real_polynomial_zero (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ)
    (hom : ∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) y) G =
      c ^ (q+1) * eval (Sum.elim x y) G)
    (real : ∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0)
    (diag : ∀ x ∈ cone K, eval (Sum.elim x (star x)) G = 0) : G = 0 := by
  have hp := Polarizable.polynomial G
  have hall := h.real_dense_compact hK hp (fun c x y => hom c x (star y))
    (hp.hermitian real) diag
  apply MvPolynomial.funext
  intro z
  let x : Vec := fun i => z (Sum.inl i)
  let y : Vec := fun i => z (Sum.inr i)
  have he : Sum.elim x y = z := by
    funext i
    cases i <;> rfl
  have hz := hall x (star y)
  simpa only [star_star,he,map_zero] using hz

end Levi.CP2
