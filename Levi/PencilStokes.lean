import Levi.PencilArcs
import Levi.PencilGrid
import Levi.PencilInfinity
import Levi.PencilVariation

/-!
# Stokes across a finite family of critical curves

A discrete alternative to the cutoff argument of §10. Apply Stokes
on the regular squares of a grid, and use the oscillation of the
continuous coefficient on each remaining square. The total perimeter
of these remaining squares is bounded independently of the mesh.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Finset

/-- Only the real part is needed for the final sign. -/
def PositiveAt (B : ℂ → ℂ) (z : ℂ) : Prop :=
  ContDiffAt ℝ 1 B z ∧ 0 ≤ (dbar B z).re

variable {B : ℂ → ℂ} {K : Set ℂ}

private theorem flux_estimate (hc : Continuous B)
    (hp : ∀ z ∉ K, PositiveAt B z) {s : Finset ℂ} {h ε : ℝ}
    (hh : 0 < h) (he : 0 < ε) (hs : ∀ z ∈ K, ∃ w ∈ s, dist z w ≤ h)
    (x y : ℝ) (n : ℕ)
    (ho : ∀ z, inSquare x y (n*h) z → ∀ w, inSquare x y (n*h) w →
      dist z w ≤ 2*h → dist (B z) (B w) ≤ ε) :
    -(50 * (s.card * h) * ε) ≤ flux B x y (n*h) := by
  obtain ⟨t, ht, hsize, hgood⟩ := cover_grid hh hs x y n
  let F := fun p : ℕ × ℕ => flux B (x+p.1*h) (y+p.2*h) h
  rw [flux_grid hc]
  calc
    -(50 * (s.card * h) * ε) = ((s.card:ℝ) * 25) * (-(2*h*ε)) := by ring
    _ ≤ (t.card:ℝ) * (-(2*h*ε)) := by
      apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr (by positivity))
      exact_mod_cast hsize
    _ = ∑ _p ∈ t, -(2*h*ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ t, F p := by
      apply sum_le_sum
      intro p hpt
      apply flux_lower hc hh
      intro z w hz hw
      exact ho z (hz.grid (ht hpt) hh) w (hw.grid (ht hpt) hh) (hz.dist_le hw)
    _ ≤ ∑ p ∈ range n ×ˢ range n, F p := by
      apply sum_le_sum_of_subset_of_nonneg ht
      intro p hpn hpt
      apply flux_nonneg hh
      intro z hz
      obtain ⟨hd,hb⟩ := hp z (hgood p hpn hpt z hz)
      refine ⟨hd, ?_⟩
      rw [dbar,Complex.div_ofNat_re] at hb
      linarith

/-- The flux stays nonnegative even when the boundary cuts the critical
value set or several critical arcs meet at the same point. -/
theorem flux_across (hc : Continuous B) (hK : Thin K)
    (hp : ∀ z ∉ K, PositiveAt B z) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ flux B x y r := by
  by_contra! hf
  obtain ⟨C,hC,hcov⟩ := hK
  let ε := -flux B x y r / (50*C+1)
  have hε : 0 < ε := div_pos (neg_pos.mpr hf) (by positivity)
  have small : flux B x y r < -(50*C*ε) := by
    have he : ε * (50*C+1) = -flux B x y r := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_square x y r).uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max r (2*r/δ))
  obtain ⟨hnr,hnd⟩ := max_lt_iff.mp hn
  have hn' : 0 < (n:ℝ) := hr.trans hnr
  let h := r/n
  have hh : 0 < h := div_pos hr hn'
  have h₁ : h ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using hnr.le)
  have h₂ : 2*h < δ := by
    rw [show 2*h = 2*r/n from (mul_div_assoc _ _ _).symm]
    exact (div_lt_iff₀ hn').mpr (by rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp hnd)
  have h₃ : (n:ℝ)*h = r := mul_div_cancel₀ r hn'.ne'
  obtain ⟨s,hs,hcov'⟩ := hcov h hh h₁
  apply (not_le.mpr small)
  calc
    -(50*C*ε) ≤ -(50*(s.card*h)*ε) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (by gcongr) hε.le)
    _ ≤ flux B x y r := by
      rw [← h₃]
      apply flux_estimate hc hp hh hε hcov'
      rw [h₃]
      exact fun z hz w hw hd => (hmod z hz w hw (hd.trans_lt h₂)).le

/-- A simple pole of positive real residue is incompatible with the
regular variation inequality and continuous extension across K. -/
theorem no_positive_residue (hc : Continuous B) (hK : Thin K)
    (hp : ∀ z ∉ K, PositiveAt B z) {a : ℝ} (ha : 0 < a)
    (hl : Tendsto (fun z => z * B z) (cocompact ℂ) (𝓝 (-(a:ℂ)))) : False := by
  obtain ⟨R,hR,hneg⟩ := flux_negative hc ha hl
  exact (not_le.mpr hneg) (flux_across hc hK hp _ _ (by positivity))

end Levi.ConePencil
