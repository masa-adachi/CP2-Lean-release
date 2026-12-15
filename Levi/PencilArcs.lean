import Levi.PencilGrid
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering the singular parameters on the pencil base

A compact arc with Lipschitz constant L on the unit interval admits a
cover by closed h-balls with cardinality at most L/h + 2. Finite unions
of these arcs and isolated parameters therefore have uniformly bounded
covering numbers after multiplication by h. Intersections of arcs and
multiple parametrizations are allowed.
-/

noncomputable section
namespace Levi.ConePencil
open Set
open scoped NNReal

/-- The metric covering estimate used to remove the exceptional set in §10. -/
def Thin (K : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∃ s : Finset ℂ, (s.card : ℝ) * h ≤ C ∧ ∀ z ∈ K, ∃ w ∈ s, dist z w ≤ h

namespace Thin

variable {K L : Set ℂ}

/-- The same cover suffices for every subset. -/
theorem mono (hK : Thin K) (hs : L ⊆ K) : Thin L := by
  obtain ⟨C, hC, h⟩ := hK
  refine ⟨C, hC, fun r hr hr' => ?_⟩
  obtain ⟨s, hc, hd⟩ := h r hr hr'
  exact ⟨s, hc, fun z hz => hd z (hs hz)⟩

theorem of_finite (hK : K.Finite) : Thin K := by
  refine ⟨hK.toFinset.card, Nat.cast_nonneg _, fun h hh hh' =>
    ⟨hK.toFinset, mul_le_of_le_one_right (Nat.cast_nonneg _) hh', ?_⟩⟩
  intro z hz
  exact ⟨z, hK.mem_toFinset.mpr hz, (dist_self _).le.trans hh.le⟩

theorem union (hK : Thin K) (hL : Thin L) : Thin (K ∪ L) := by
  classical
  obtain ⟨C, hC, u⟩ := hK
  obtain ⟨D, hD, v⟩ := hL
  refine ⟨C+D, add_nonneg hC hD, fun h hh hh' => ?_⟩
  obtain ⟨s, hs, us⟩ := u h hh hh'
  obtain ⟨t, ht, vt⟩ := v h hh hh'
  refine ⟨s ∪ t, ?_, ?_⟩
  · have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + t.card := by
      exact_mod_cast Finset.card_union_le s t
    exact (mul_le_mul_of_nonneg_right hcard hh.le).trans (by rw [add_mul]; exact add_le_add hs ht)
  · rintro z (hz | hz)
    · obtain ⟨w, hw, hd⟩ := us z hz
      exact ⟨w, Finset.mem_union.mpr (.inl hw), hd⟩
    · obtain ⟨w, hw, hd⟩ := vt z hz
      exact ⟨w, Finset.mem_union.mpr (.inr hw), hd⟩

theorem finite_iUnion {ι : Type*} [Fintype ι] {K : ι → Set ℂ}
    (hK : ∀ i, Thin (K i)) : Thin (⋃ i, K i) := by
  classical
  suffices ∀ s : Finset ι, Thin (⋃ i ∈ s, K i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using of_finite (finite_empty : (∅ : Set ℂ).Finite)
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hK i).union ih

/-- Subdivide the unit interval and use the image of its uniform mesh as centers. -/
theorem of_lipschitz {γ : ℝ → ℂ} {L : ℝ≥0} (hγ : LipschitzOnWith L γ (Icc 0 1)) :
    Thin (γ '' Icc 0 1) := by
  classical
  refine ⟨(L : ℝ) + 2, by positivity, fun h hh hh' => ?_⟩
  let n := ⌊(L : ℝ) / h⌋₊ + 1
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hL : (L : ℝ) < (n : ℝ) * h := by
    apply (div_lt_iff₀ hh).mp
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((L : ℝ) / h)
  let grid := (Finset.range (n + 1)).image (fun m : ℕ => γ ((m : ℝ) / n))
  refine ⟨grid, ?_, ?_⟩
  · have hc : (grid.card : ℝ) ≤ (n : ℝ) + 1 := by
      have b : grid.card ≤ n + 1 := Finset.card_image_le.trans (Finset.card_range _).le
      exact_mod_cast b
    have hf := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg L) hh.le))
    have hu := mul_le_mul_of_nonneg_right hc hh.le
    simp only [n, Nat.cast_add, Nat.cast_one] at hu
    linarith only [hu, hf, hh']
  · rintro _ ⟨t, ht, rfl⟩
    let m := ⌊t * (n : ℝ)⌋₊
    have hm : (m : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg ht.1 hn.le)
    have hmn : m ≤ n := Nat.cast_le (α := ℝ) |>.mp <|
      hm.trans (mul_le_of_le_one_left hn.le ht.2)
    have hmt := (div_le_iff₀ hn).mpr hm
    have hmem : (m : ℝ) / n ∈ Icc 0 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn.le, hmt.trans ht.2⟩
    refine ⟨γ ((m : ℝ) / n), Finset.mem_image.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), rfl⟩, ?_⟩
    have hd : dist t ((m : ℝ) / n) ≤ 1 / (n : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmt), sub_le_iff_le_add,
        ← add_div, le_div_iff₀ hn, add_comm]
      exact (Nat.lt_floor_add_one _).le
    calc
      _ ≤ (L : ℝ) * dist t ((m : ℝ) / n) := hγ.dist_le_mul t ht _ hmem
      _ ≤ (L : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hd L.coe_nonneg
      _ ≤ h := by rw [← mul_div_assoc, mul_one, div_le_iff₀ hn, mul_comm]; exact hL.le

/-- The derivative on a compact regular arc is bounded, even at its endpoints. -/
theorem of_contDiffOn {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    Thin (γ '' Icc 0 1) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image
    (hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).nnnorm
  exact of_lipschitz ((convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_fderivWithin_le
    (hγ.differentiableOn le_rfl) (C := L) (fun x hx => hL (mem_image_of_mem _ hx)))

/-- Finite exceptional parameters together with any finite family of C¹ arcs. -/
theorem of_arcs {ι : Type*} [Fintype ι] {s : Set ℂ} (hs : s.Finite)
    {γ : ι → ℝ → ℂ} (hγ : ∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) :
    Thin (s ∪ ⋃ i, γ i '' Icc 0 1) :=
  (of_finite hs).union (finite_iUnion (fun i => of_contDiffOn (hγ i)))

/-- Every open ball contains a parameter off the exceptional set. A square
inside the ball has n² cells, while only linearly many can meet K. -/
theorem dense_compl (hk : Thin K) : Dense Kᶜ := by
  obtain ⟨C, _, hc⟩ := hk
  rw [Metric.dense_iff]
  intro z r hr
  let a := r / 3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max a (25*C/a))
  obtain ⟨hna, hnc⟩ := max_lt_iff.mp hn
  have hn' := ha.trans hna
  let h := a / n
  have hh : 0 < h := div_pos ha hn'
  have hside : (n : ℝ) * h = a := by unfold h; rw [mul_div_cancel₀ _ hn'.ne']
  obtain ⟨s, hs, hs'⟩ := hc h hh ((div_lt_one hn').mpr hna).le
  obtain ⟨t, _, ht, hoff⟩ := cover_grid hh hs' z.re z.im n
  by_contra hempty
  have hall : Finset.range n ×ˢ Finset.range n ⊆ t := by
    intro p hp
    by_contra hpt
    let w : ℂ := ⟨z.re + p.1*h, z.im + p.2*h⟩
    have hw : inSquare (z.re + p.1*h) (z.im + p.2*h) h w :=
      ⟨⟨le_rfl, le_add_of_nonneg_right hh.le⟩, ⟨le_rfl, le_add_of_nonneg_right hh.le⟩⟩
    have hw' := hw.grid hp hh
    rw [hside] at hw'
    have hz : inSquare z.re z.im a z :=
      ⟨⟨le_rfl, le_add_of_nonneg_right ha.le⟩, ⟨le_rfl, le_add_of_nonneg_right ha.le⟩⟩
    exact hempty ⟨w, Metric.mem_ball.mpr ((hw'.dist_le hz).trans_lt
      (by unfold a; linarith)), hoff p hp hpt w hw⟩
  have hcard := (Finset.card_le_card hall).trans ht
  rw [Finset.card_product, Finset.card_range] at hcard
  have hbound : (n : ℝ)*n ≤ (s.card : ℝ)*25 := by exact_mod_cast hcard
  have hle := mul_le_mul_of_nonneg_right hbound hh.le
  rw [mul_assoc, hside] at hle
  linarith only [hle, (div_lt_iff₀ ha).mp hnc, hs]

end Thin
end Levi.ConePencil
