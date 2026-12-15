import Levi.Least

/-!
# An irreducible equation along a holomorphic disc germ

A homogeneous equation containing an analytic disc admits an irreducible
homogeneous equation containing the same germ. The proof works before
continuation along plaques. It uses only isolated zeros in one variable
and the scaling calculation for factors of homogeneous polynomials.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology MvPolynomial

private theorem disc_product {v : ℂ → Vec} (ha : AnalyticAt ℂ v 0)
    {a b : Least.R} (hz : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) (a*b) = 0) :
    (∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) a = 0) ∨ (∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) b = 0) := by
  have h (G : Least.R) : AnalyticAt ℂ (fun z => eval (v z) G) 0 :=
    (EntirePolynomial.eval_analyticAt G (v 0)).comp (f := v) ha
  rcases (h a).eventually_eq_zero_or_eventually_ne_zero with he|hne
  · exact Or.inl he
  right
  apply (h b).frequently_zero_iff_eventually_zero.mp
  apply Eventually.frequently
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,hne] with z hza hn
  rw [map_mul] at hza
  exact (mul_eq_zero.mp hza).resolve_left hn

/-- Extract an irreducible projective equation on the given germ. -/
theorem disc_factor {n : ℕ} {v : ℂ → Vec} (hv : v 0 ≠ 0) (ha : AnalyticAt ℂ v 0)
    (f : Vec → ℂ) (hf : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ n * f w) (hne : ∃ w, f w ≠ 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) :
    ∃ (q : ℕ) (G : MvPolynomial (Fin 3) ℂ), Irreducible G ∧
      (∀ (c : ℂ) w, eval (c • w) G = c ^ (q+1) * eval w G) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) G = 0 := by
  classical
  let good := fun d : ℕ => ∃ G : Least.R, G ≠ 0 ∧
    (∀ (c : ℂ) w, eval (c • w) G = c ^ d * eval w G) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), v z ≠ 0 ∧ eval (v z) G = 0
  have hcone := ha.continuousAt.eventually_ne hv
  have hex : ∃ d, good d := by
    obtain ⟨G,hG⟩ := EntirePolynomial.exists_eval f hf hom
    obtain ⟨w,hw⟩ := hne
    refine ⟨n,G,?_,?_,?_⟩
    · intro he
      exact hw ((hG w).symm.trans (by rw [he,map_zero]))
    · intro c x
      rw [hG,hom,hG]
    · filter_upwards [hcone,hz] with z hn he
      exact ⟨hn,(hG _).trans he⟩
  obtain ⟨G,hG,hh,hzG⟩ := Nat.find_spec hex
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) G = 0 := hzG.mono fun _ h => h.2
  have hnu : ¬ IsUnit G :=
    fun hu => (hu.map (eval (v 0))).ne_zero hzero.self_of_nhds
  have hdeg : Nat.find hex ≠ 0 := fun he => hnu (Least.unit_of_degree_zero hG (he ▸ hh))
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
  refine ⟨q,G,⟨hnu,?_⟩,by rw [hq] at hh; exact hh,hzero⟩
  intro a b he
  rw [he] at hG hh hzero
  obtain ⟨r,s,hrs,har,hbs⟩ := Least.homogeneous_factors hG hh
  rcases disc_product ha hzero with hza|hzb
  · right
    have hmin := Nat.find_min' hex (m := r)
      ⟨a,left_ne_zero_of_mul hG,har,hcone.and hza⟩
    have hs : s = 0 := by omega
    exact Least.unit_of_degree_zero (right_ne_zero_of_mul hG) (hs ▸ hbs)
  · left
    have hmin := Nat.find_min' hex (m := s)
      ⟨b,right_ne_zero_of_mul hG,hbs,hcone.and hzb⟩
    have hr : r = 0 := by omega
    exact Least.unit_of_degree_zero (left_ne_zero_of_mul hG) (hr ▸ har)

end Levi.CP2
