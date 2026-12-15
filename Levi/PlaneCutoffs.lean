import Levi.DistanceCut
import Levi.BoxCutoffs
import Levi.DensityContinuous

/-!
# Transverse cutoffs without a complete metric or a covering

Use the distance to the complement in the whole transverse disk.
The nearest omitted point may vary with the point at which the
Lipschitz bound is requested.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric MeasureTheory
open scoped NNReal

variable {Ω : Set ℂ} {x : ℂ}
local notation "𝔻" => ball (0:ℂ) 1

theorem unit_outside (hb : Ω ⊆ 𝔻) : (1:ℂ) ∈ Ωᶜ :=
  fun h => by simpa [mem_ball] using hb h

theorem unit_dist_bound (hb : Ω ⊆ 𝔻) (x : ℂ) : infDist x Ωᶜ ≤ 2 := by
  by_cases h : x ∈ Ω
  · apply (infDist_le_dist_of_mem (unit_outside hb)).trans
    apply (dist_triangle x 0 1).trans
    simpa using (show dist x 0 + 1 ≤ 2 by linarith [mem_ball.mp (hb h)])
  · rw [infDist_zero_of_mem (show x ∈ Ωᶜ from h)]
    exact zero_le_two

theorem density_distance (ho : IsOpen Ω) (hb : Ω ⊆ 𝔻) (hx : x ∈ Ω) :
    punctureWeight Ωᶜ x ≤ diskDensity Ω x := by
  obtain ⟨p,hp,he⟩ := ho.isClosed_compl.exists_infDist_eq_dist ⟨_,unit_outside hb⟩ x
  have hs : Ω ⊆ ball p 8 := by
    intro y hy
    apply mem_ball.mpr
    have h := dist_triangle y x p
    have h' := dist_triangle y 0 x
    rw [dist_comm 0 x] at h'
    linarith [mem_ball.mp (hb hy),mem_ball.mp (hb hx),unit_dist_bound hb x]
  rw [punctureWeight,he,dist_eq_norm]
  exact puncture_lower hp hs (ho.mem_nhds hx)

theorem plane_cut_control (ho : IsOpen Ω) (hb : Ω ⊆ 𝔻) (n : ℕ) (hx : x ∈ Ω) :
    ∃ K : ℝ≥0, (K:ℝ) ≤ 2 * stepSize n * |diskDensity Ω x| ∧
      ∃ U ∈ 𝓝 x, LipschitzOnWith K (distanceCut Ωᶜ n) U := by
  obtain ⟨K,hK,h⟩ := distanceCut_control ho.isClosed_compl ⟨_,unit_outside hb⟩
    (not_not.mpr hx) (unit_dist_bound hb x) n
  exact ⟨K,hK.trans (mul_le_mul_of_nonneg_left
    ((density_distance ho hb hx).trans (le_abs_self _))
    (mul_nonneg zero_le_two (stepSize_pos n).le)),h⟩

/-- The cutoffs needed for the test in (5.4), on an arbitrary deleted
open subset of the unit disk. -/
theorem plane_cutoffs (ho : IsOpen Ω) (hb : Ω ⊆ 𝔻)
    {S : Set (ℂ × ℂ)} {χ : ℂ × ℂ → ℝ}
    (hc : HasCompactSupport χ) (hs : MeasurableSet S) (hsub : S ⊆ Prod.snd ⁻¹' Ω)
    (hχ : tsupport χ ∩ (Prod.snd ⁻¹' Ω) ⊆ S) :
    Nonempty (Plaque.Cutoffs volume S χ (fun z => diskDensity Ω z.2)) := by
  have hn : (Ωᶜ).Nonempty := ⟨_,unit_outside hb⟩
  exact Plaque.box_cutoffs (η := distanceCut Ωᶜ) (ε := fun n => 2 * stepSize n)
    (distanceCut_lip ho.isClosed_compl hn (unit_dist_bound hb))
    (fun n => by simpa using distanceCut_support Ωᶜ n)
    (fun n z => distanceCut_range (unit_dist_bound hb z) n)
    (fun _ hz => distanceCut_limit ho.isClosed_compl hn (not_not.mpr hz))
    (fun n => mul_nonneg zero_le_two (stepSize_pos n).le)
    (by simpa using stepSize_zero.const_mul 2)
    (fun n _ hx => plane_cut_control ho hb n hx) hc hs hsub hχ

end Levi.Transverse
