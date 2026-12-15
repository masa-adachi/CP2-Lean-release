import Levi.SmoothDensity
import Levi.SmoothDiscs
import Levi.Uniqueness
import Levi.DiscFactor
import Levi.Polarization

/-!
# Real polynomial equations on a smooth Levi-flat in the projective plane

This proof does not assume a foliation on the ambient surface. For each
polar, take the closed subset where it vanishes along all local discs.
Two such subsets intersect, and their intersection still carries discs.
An irreducible germ equation therefore divides every other nontrivial
polar vanishing on a plaque. This also covers degenerate polars.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MvPolynomial

variable {K : Set P} {p : P} {m n : ℕ} {f g : Vec → ℂ}

/-- Vanishing on one K-plaque forces vanishing on every other plaque
that has a nonzero homogeneous equation. -/
theorem SmoothLeviFlat.core_inclusion (h : SmoothLeviFlat K)
    (hf : Differentiable ℂ f) (hF : ∀ (c : ℂ) w, f (c • w) = c ^ m * f w)
    (hn : ∃ w, f w ≠ 0)
    (hg : Differentiable ℂ g) (hG : ∀ (c : ℂ) w, g (c • w) = c ^ n * g w)
    (hne : (SmoothCore K g).Nonempty) :
    SmoothCore K f ⊆ SmoothCore K g := by
  intro x hx
  obtain ⟨S⟩ := h.patches x hx.1
  obtain ⟨v,ha,hv⟩ := S.lift_slice
  obtain ⟨hv0,he⟩ := hv.self_of_nhds
  have hin : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K := by
    filter_upwards [hv,S.in_set] with z hz hk
    obtain ⟨hw,hw'⟩ := hz
    exact ⟨hw,by rwa [hw']⟩
  have hz := hx.2 v hv0 (he.trans S.base) ha hin
  obtain ⟨q,G,hir,hom,hGv⟩ := disc_factor hv0 ha f hf hF hn hz
  let u : Vec → ℂ := fun w => eval w G
  have hu : Differentiable ℂ u := fun w => (Levi.EntirePolynomial.eval_analyticAt G w).differentiableAt
  have hxu : x ∈ SmoothCore K u := S.core_of_slice (f := u) hom hv hGv
  let T := SmoothCore K u ∩ SmoothCore K g
  have hT : T.Nonempty := (h.core_discs hu hom).intersects (h.core_discs hg hG)
    ⟨x,hxu⟩ hne (h.core_closed hu hom).isCompact (h.core_closed hg hG).isCompact
  have hd : HasDiscs T := h.discs.restrict (fun _ ht => ht.1.1)
    ((h.core_retains hu hom).inter (h.core_retains hg hG))
  obtain ⟨Q,hQ⟩ := Levi.EntirePolynomial.exists_eval g hg hG
  have hzG : ∀ w ∈ cone T, eval w G = 0 := by
    rintro w ⟨hw,hw',_⟩
    exact h.core_zero hu hom w ⟨hw,hw'⟩
  have hzQ : ∀ w ∈ cone T, eval w Q = 0 := by
    rintro w ⟨hw,_,hw'⟩
    exact (hQ w).trans (h.core_zero hg hG w ⟨hw,hw'⟩)
  obtain ⟨R,hR⟩ := hd.principal hT hir hzG hzQ
  refine S.core_of_slice hG hv ?_
  filter_upwards [hGv] with z hez
  rw [← hQ,hR,map_mul,hez,zero_mul]

variable {H : Vec → Vec → ℂ}

theorem polar_core (hp : Polarizable H) (herm : ∀ x y, H x y = star (H y x))
    (hom : ∀ (c : ℂ) x y, H (c • x) y = c ^ m * H x y)
    (diag : ∀ v ∈ cone K, H v v = 0) {x : Vec} (hx : x ≠ 0) (hk : mk x hx ∈ K) :
    mk x hx ∈ SmoothCore K (fun w => H w x) := by
  refine ⟨hk,?_⟩
  intro v hv he ha hvK
  obtain ⟨a,_,he'⟩ := (mk_eq_iff hv hx).mp he
  have h0 := hp.polarize ha (hvK.mono fun _ h => diag _ h)
  filter_upwards [h0] with z hz
  rw [he',herm,hom,herm (v 0) (v z),hz,star_zero,mul_zero,star_zero]

/-- Every Hermitian bihomogeneous equation vanishing on the hypersurface
is identically zero. Its diagonal need not be a regular defining function. -/
theorem SmoothLeviFlat.real_dense (h : SmoothLeviFlat K)
    (hp : Polarizable H) (hom : ∀ (c : ℂ) x y, H (c • x) y = c ^ (m+1) * H x y)
    (herm : ∀ x y, H x y = star (H y x)) (diag : ∀ v ∈ cone K, H v v = 0) :
    ∀ x y, H x y = 0 := by
  have hd (y : Vec) : Differentiable ℂ (fun w => H w y) :=
    fun w => (hp.left y w).differentiableAt
  have hom' (y : Vec) := fun (c : ℂ) x => hom c x y
  have hz (x : Vec) (hx : x ∈ cone K) (y : Vec) (hy : y ∈ cone K) : H x y = 0 := by
    by_cases hn : ∃ w, H w x ≠ 0
    · obtain ⟨hx0,hxK⟩ := hx
      obtain ⟨hy0,hyK⟩ := hy
      have cx := polar_core hp herm hom diag hx0 hxK
      have cy := polar_core hp herm hom diag hy0 hyK
      have hc := h.core_inclusion (hd x) (hom' x) hn (hd y) (hom' y) ⟨_,cy⟩ cx
      exact h.core_zero (hd y) (hom' y) x ⟨hx0,hc⟩
    · rw [herm,not_ne_iff.mp (not_exists.mp hn y),star_zero]
  have hxy (y : Vec) (hy : y ∈ cone K) : ∀ x, H x y = 0 :=
    h.dense_cone m _ (hd y) (hom' y) (fun x hx => hz x hx y hy)
  intro x y
  apply h.dense_cone m _ (hd y) (hom' y) _ x
  intro z hzk
  rw [herm,hxy z hzk,star_zero]

/-- Nonexistence for compact smooth Levi-flats contained in a nonzero
real-valued bihomogeneous polynomial equation. The only degree condition
is scaling of the polynomial in its first group of three variables. -/
theorem no_real_algebraic {G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ}
    (hom : ∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) (star y)) G =
      c ^ (m+1) * eval (Sum.elim x (star y)) G)
    (real : ∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0)
    (nonzero : G ≠ 0)
    (vanish : ∀ x ∈ cone K, eval (Sum.elim x (star x)) G = 0) :
    ¬ SmoothLeviFlat K := by
  intro hk
  have hp := Polarizable.polynomial G
  have hid := hk.real_dense hp hom (hp.hermitian real) vanish
  apply nonzero
  apply MvPolynomial.funext
  intro x
  have he : Sum.elim (x ∘ Sum.inl) (star (star (x ∘ Sum.inr))) = x := by
    rw [star_star]
    funext i
    cases i <;> rfl
  rw [map_zero]
  exact (congrArg (fun w => eval w G) he.symm).trans
    (hid (x ∘ Sum.inl) (star (x ∘ Sum.inr)))

end Levi.CP2
