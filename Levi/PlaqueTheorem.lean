import Levi.DeletedInterior
import Levi.EllipticFields

/-!
# Proposition 5.2 for a deleted transverse domain

On a compact neighborhood of the smaller set, pointwise ellipticity gives
all the uniform constants needed for the difference quotient estimates.
The open set on which the equation holds can have arbitrary transverse
holes. The smaller compact set may meet their boundary.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Set Metric

local notation "X" => ℂ × ℂ
variable {Ω : Set ℂ} {V U : Set X} {q b : X → ℝ} {A : X → Bilinear (Cot X)}
  {ι : Type*} [Fintype ι]

theorem proposition_5_2 (B : Basis ι ℝ X)
    (ho : IsOpen Ω) (hb : Ω ⊆ ball (0:ℂ) 1) (hv : IsOpen V)
    (hu : IsCompact U) (hs : U ⊆ V)
    {v : X} (hz : v.2 = 0)
    (ha : ContDiffOn ℝ 1 A V) (hb' : ContDiffOn ℝ 1 b V)
    (hp : ∀ x ∈ V, ∀ u ≠ 0, 0 < A x u u) (hpos : ∀ x ∈ V, 0 < b x)
    (hq : ContDiffOn ℝ 2 q (domain Ω V))
    (hd : ∀ z ∈ domain Ω V, divFlux B A q z = b z * densityOn Ω z ^ 2 * reaction (q z))
    (h : FirstEnergy Ω V q) :
    SecondEnergy Ω U q v := by
  obtain ⟨L,hL,hUL,hLV⟩ := exists_compact_between hu hv hs
  obtain ⟨k,C,H⟩ := fields_of_compact hv hL hLV ha hb' hp hpos v
  have hsub : interior L ⊆ V := interior_subset.trans hLV
  have hdom : domain Ω (interior L) ⊆ domain Ω V := fun _ hx => ⟨hsub hx.1,hx.2⟩
  exact deleted_interior B ho hb isOpen_interior hu hUL hz
    (H.mono (fun _ hx => interior_subset hx.1)) (hq.mono hdom)
    (fun z hz' => hd z (hdom hz')) (h.mono hsub)

end Levi.Transverse.Plaque
