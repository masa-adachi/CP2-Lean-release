import Levi.ManuscriptGluing
import Levi.ClassicalPlaque

/-!
# Removing the scalar forcing term in (5.2)

In any adapted frame the logarithmic correction q is the sum of u and
the local reference error. Subtract the pullback of the transverse
curvature equation from the scalar equation in (4.1). The final transfer
to Euclidean divergence form uses the coordinate formula for the
Laplacian, independently of the particular function q.
-/

noncomputable section
namespace Levi.CP2.Background
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ N : Operator}
    {u : P → ℝ} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    {d : ℕ} {F : Form d} {T : Set (ℂ × ℂ)}
variable (D : Background B Δ)

def plaqueQ (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ) (i : I) (u : P → ℝ)
    (z : ℂ × ℂ) := (u + D.localError K j χ i) ((B.e i).symm z)

theorem smooth_corrected_error (h : Presents F B) (hk : B.atlas.Witness K)
    (hl : DiskLifting B K) (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk hl A) Δ N u)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    SmoothScalarAt (u + D.localError K j χ i) x := by
  have hρ := (hl i _ ((offTrace_iff hk.saturated hi).mpr hx)).log_density.2.1
  exact (hu.1 x hx).add (((D.smooth_b i x hi).add
    (D.smooth_offset h.smoothPull hk hl A x hx)).sub (h.smooth_pull hi hρ))

theorem smooth_plaque (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) (hu : Corrected (D.initial h hk hl A) Δ N u)
    (hT : T ⊆ (B.e i).target ∩ (Prod.snd ⁻¹' offTrace B K i)) :
    ContDiffOn ℝ 2 (D.plaqueQ K j χ i u) T := by
  intro z hz
  obtain ⟨hz',ht⟩ := hT hz
  have he : B.t i ((B.e i).symm z) = z.2 := congrArg Prod.snd ((B.e i).right_inv hz')
  have hi := (B.e i).map_target hz'
  have hx := (offTrace_iff hk.saturated hi).mp (by rw [he]; exact ht)
  have hs := h.weight_pull_box hi (D.smooth_corrected_error h hk hl A hu hi hx)
  rw [(B.e i).right_inv hz'] at hs
  exact (hs.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

theorem corrected_laplacian (h : Presents F B) (hk : B.atlas.Witness K)
    (hl : DiskLifting B K) (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk hl A) Δ N u)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    Δ (u + D.localError K j χ i) x =
      D.a i x * boxDensity B K i x ^ 2 * reaction ((u + D.localError K j χ i) x) := by
  let g := fun z => Real.log (diskDensity (offTrace B K i) z)
  have hp := boxDensity_pos hk hi hx
  have hg : ContDiffAt ℝ ∞ g (B.t i x) ∧ planarLap g (B.t i x) = boxDensity B K i x ^ 2 :=
    (hl i _ ((offTrace_iff hk.saturated hi).mpr hx)).log_density.2
  let r := D.offset K j χ
  let q := u + D.localError K j χ i
  have hq : SmoothScalarAt q x := D.smooth_corrected_error h hk hl A hu hi hx
  have hr : SmoothScalarAt r x := D.smooth_offset h.smoothPull hk hl A x hx
  have hρ : SmoothScalarAt (fun y => g (B.t i y)) x := h.smooth_pull hi hg.1
  have he : (fun y => q y + g (B.t i y)) = fun y => u y + (D.b i y + r y) := by
    funext y
    simp only [q,g,r,Pi.add_apply,localError,errorLog,boxDensity]
    ring
  have hd : Δ q x + D.a i x * boxDensity B K i x ^ 2 = Δ u x + D.Q r x := by
    rw [← hg.2,← D.pull i x hi g hg.1,← D.add _ _ _ hq hρ,he,D.Q_eq hr hi,
      D.add u (fun y => D.b i y + r y) x (hu.1 x hx) ((D.smooth_b i x hi).add hr)]
  have hm : D.E r x * Real.exp (2 * u x) =
      D.a i x * boxDensity B K i x ^ 2 * Real.exp (2 * q x) := by
    rw [E,D.mass_eq i x hi,mul_assoc,← Real.exp_add]
    have he' : 2 * r x + 2 * u x = 2 * (r x + u x) := by ring
    rw [he']
    apply frame_length hp
    simp only [q,r,Pi.add_apply,localError,errorLog]
    ring
  have hs : Δ u x + D.Q r x - D.E r x * Real.exp (2 * u x) = 0 := hu.2.2.1 x hx
  rw [hm,← hd] at hs
  change Δ q x = _ * reaction (q x)
  unfold reaction
  linarith only [hs]

variable {ι : Type*} [Fintype ι] {G : ℂ × ℂ → Bilinear (Cot (ℂ × ℂ))}

/-- The coordinate formula is required only on the regular part of
the box and for smooth germs. There is no regularity input on its trace. -/
theorem div_plaque (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) (hu : Corrected (D.initial h hk hl A) Δ N u)
    (hT : T ⊆ (B.e i).target ∩ (Prod.snd ⁻¹' offTrace B K i))
    (c : Basis ι ℝ (ℂ × ℂ)) (J : ℂ × ℂ → ℝ)
    (hop : ∀ z ∈ T, ∀ f, SmoothScalarAt f ((B.e i).symm z) →
      divFlux c G (fun y => f ((B.e i).symm y)) z = J z * Δ f ((B.e i).symm z)) :
    ∀ z ∈ T, divFlux c G (D.plaqueQ K j χ i u) z =
      (J z * D.a i ((B.e i).symm z)) * diskDensity (offTrace B K i) z.2 ^ 2 *
        reaction (D.plaqueQ K j χ i u z) := by
  intro z hz
  obtain ⟨hz',ht⟩ := hT hz
  have he : B.t i ((B.e i).symm z) = z.2 := congrArg Prod.snd ((B.e i).right_inv hz')
  have hi := (B.e i).map_target hz'
  have hx := (offTrace_iff hk.saturated hi).mp (by rw [he]; exact ht)
  unfold plaqueQ
  rw [hop z hz _ (D.smooth_corrected_error h hk hl A hu hi hx),
    D.corrected_laplacian h hk hl A hu hi hx,boxDensity,he]
  ring

end Levi.CP2.Background
