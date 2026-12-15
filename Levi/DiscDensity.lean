import Levi.Targets

/-!
# Real Zariski density of a holomorphically dense disc germ

Two nearby parameters are interpolated by an affine map carrying −i
and i to them. The real-diameter identity theorem then polarizes a
diagonal equation on a common neighbourhood of both parameters.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Metric MvPolynomial

variable {v : ℂ → Vec} {H : Vec → Vec → ℂ}

/-- Joint polarization on a product of two small discs. -/
theorem Polarizable.germ_pair (hp : Polarizable H) (hv : AnalyticAt ℂ v 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), H (v z) (v z) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ᶠ s in 𝓝 (0 : ℂ), H (v s) (v t) = 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hv.eventually_analyticAt.and hz)
  have hb := ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity)
  filter_upwards [hb] with t ht
  filter_upwards [hb] with s hs
  let a := fun z : ℂ => s * (1 + Complex.I * z) / 2 + t * (1 - Complex.I * z) / 2
  have ha (z : ℂ) (hn : ‖z‖ < 2) : dist (a z) 0 < r := by
    rw [dist_zero_right]
    have ht' := mem_ball_zero_iff.mp ht
    have hs' := mem_ball_zero_iff.mp hs
    have h1 := norm_add_le (1 : ℂ) (Complex.I * z)
    have h2 := norm_sub_le (1 : ℂ) (Complex.I * z)
    rw [norm_one, norm_mul, Complex.norm_I, one_mul] at h1 h2
    dsimp [a]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_two]
    linarith [mul_le_mul_of_nonneg_left (show ‖1 + Complex.I * z‖ ≤ 3 by linarith)
      (norm_nonneg s), mul_le_mul_of_nonneg_left (show ‖1 - Complex.I * z‖ ≤ 3 by linarith)
      (norm_nonneg t)]
  have hd : Differentiable ℂ a := by
    have hi : Differentiable ℂ (fun z : ℂ => Complex.I * z) :=
      differentiable_id'.const_mul Complex.I
    exact (((differentiable_const _).add hi |>.const_mul s).div_const 2).add
      (((differentiable_const _).sub hi |>.const_mul t).div_const 2)
  have he := hp.disc (u := v ∘ a) (fun z h' =>
    (h (ha z h')).1.differentiableAt.comp z (hd z)) (fun z h' => (h (ha z h')).2)
  have h₀ : a (-Complex.I) = s := by
    simp only [a, mul_neg, Complex.I_mul_I, neg_neg]
    ring
  have h₁ : a Complex.I = t := by
    simp only [a, Complex.I_mul_I]
    ring
  simpa only [Function.comp_apply,h₀,h₁] using he

/-- Holomorphic density at a germ implies real density at the very
same germ. No assumption about continuation to a global leaf is needed. -/
theorem real_dense_germ (hv : AnalyticAt ℂ v 0)
    (hd : ∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
      (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
      (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0)
    (q : ℕ) (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ)
    (hom : ∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) y) G =
      c ^ (q+1) * eval (Sum.elim x y) G)
    (hr : ∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), eval (Sum.elim (v z) (star (v z))) G = 0) : G = 0 := by
  let H := fun x y : Vec => eval (Sum.elim x (star y)) G
  have hp : Polarizable H := Polarizable.polynomial G
  have extend (y : Vec) (h : ∀ᶠ z in 𝓝 (0 : ℂ), H (v z) y = 0) : ∀ x, H x y = 0 :=
    hd q (fun x => H x y) (fun x => (hp.left y x).differentiableAt)
      (fun c w => hom c w (star y)) h
  have all (x y : Vec) : H x y = 0 := by
    refine extend y ?_ x
    filter_upwards [hp.germ_pair hv hz] with t ht
    rw [hp.hermitian hr, extend (v t) ht y, star_zero]
  apply MvPolynomial.funext
  intro z
  let x : Vec := z ∘ Sum.inl
  let y : Vec := z ∘ Sum.inr
  have he : Sum.elim x y = z := by funext i; cases i <;> rfl
  simpa only [H,star_star,he,map_zero] using all x (star y)

end Levi.CP2
