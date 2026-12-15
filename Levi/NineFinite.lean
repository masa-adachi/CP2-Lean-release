import Levi.NineBounds

/-! # A single radius for a finite collection of compact transition families -/

noncomputable section
namespace Levi.CP2.Nine
open Set Filter Metric Topology

theorem finite_uniform_bounds {I : Type} [Finite I] [Nonempty I] {X : Type*}
    [TopologicalSpace X] {s : I → Set X} (hs : ∀ i, IsCompact (s i))
    (Z Y : I → X → ℂ → ℂ) (Φ : I → X → ℂ × ℂ → ℂ)
    (h0 : ∀ i x, x ∈ s i → Z i x 0 = 0 ∧ Y i x 0 = 0)
    (hZ : ∀ i x, x ∈ s i → ContinuousAt (fun p : X × ℂ => deriv (Z i p.1) p.2) (x,0))
    (hY : ∀ i x, x ∈ s i → ContinuousAt (fun p : X × ℂ => deriv (Y i p.1) p.2) (x,0))
    (hd : ∀ i x, x ∈ s i → ∀ᶠ p : X × ℂ in 𝓝 (x,0),
      DifferentiableAt ℂ (Z i p.1) p.2 ∧ DifferentiableAt ℂ (Y i p.1) p.2)
    (hc : ∀ i x, x ∈ s i → ‖deriv (Y i x) 0‖ < 1)
    (hΦ : ∀ i x, x ∈ s i → ContinuousAt (fun p : X × (ℂ × ℂ) => Φ i p.1 p.2) (x,0))
    (he : ∀ i x, x ∈ s i → ∀ᶠ p : X × (ℂ × ℂ) in 𝓝 (x,0),
      DifferentiableAt ℂ (Φ i p.1) p.2) :
    ∃ d γ C : ℝ, 0 < d ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < C ∧ ∀ i x, x ∈ s i →
      (∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ (Z i x) y ∧ DifferentiableAt ℂ (Y i x) y ∧
        ‖Z i x y‖ ≤ C * ‖y‖ ∧ ‖Y i x y‖ ≤ γ * ‖y‖ + C * ‖y‖ ^ 2) ∧
      (∀ y v : ℂ, ‖y‖ ≤ d → ‖v‖ ≤ d → DifferentiableAt ℂ (Φ i x) (y,v) ∧
        ‖Φ i x (y,v)‖ ≤ C) := by
  choose d γ C hd' hγ hγ' hC H using fun i =>
    uniform_bounds (hs i) (Z i) (Y i) (Φ i) (h0 i) (hZ i) (hY i) (hd i) (hc i) (hΦ i) (he i)
  obtain ⟨j,hj⟩ := Finite.exists_min d
  obtain ⟨k,hk⟩ := Finite.exists_max γ
  obtain ⟨l,hl⟩ := Finite.exists_max C
  refine ⟨d j,γ k,C l,hd' j,hγ k,hγ' k,hC l,?_⟩
  intro i x hx
  obtain ⟨h₁,h₂⟩ := H i x hx
  constructor
  · intro y hy
    obtain ⟨dZ,dY,hz,hy'⟩ := h₁ y (hy.trans (hj i))
    exact ⟨dZ,dY,hz.trans (mul_le_mul_of_nonneg_right (hl i) (norm_nonneg _)),
      hy'.trans (add_le_add (mul_le_mul_of_nonneg_right (hk i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)))⟩
  · intro y v hy hv
    obtain ⟨ha,hb⟩ := h₂ y v (hy.trans (hj i)) (hv.trans (hj i))
    exact ⟨ha,hb.trans (hl i)⟩

end Levi.CP2.Nine
