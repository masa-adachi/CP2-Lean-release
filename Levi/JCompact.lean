import Levi.JRadial
import Levi.JAngle

/-!
# Compact sectors in the space of radii and lifted angles

A common phase is fixed by making the first argument zero. The bound
on angular spread now bounds all three arguments on the real line.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set

def region (_d : ℕ) (S : Set Vec) (a b δ : ℝ) : Set (Tri × Tri) :=
  {p | Bounds a b p.1 ∧ (∑ i, p.1 i) = 1 ∧ p.2 0 = 0 ∧ spread p.2 ≤ δ ∧ vec p.1 p.2 ∈ S}

theorem continuous_vec : Continuous (fun p : Tri × Tri => vec p.1 p.2) :=
  continuous_pi fun i => continuous_polar.comp (f := fun p : Tri × Tri => (p.1 i, p.2 i))
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem compact_region {d : ℕ} {c a b δ : ℝ} {S : Set Vec} (hs : Trapped d S)
    (B : Barrier d c a b) : IsCompact (region d S a b δ) := by
  have hr : IsCompact (Icc (0 : Tri) 1) := isCompact_Icc
  have ht : IsCompact (Icc (fun _ : Fin 3 => -δ) (fun _ => δ)) := isCompact_Icc
  refine (hr.prod ht).of_isClosed_subset ?_ ?_
  · have hsum : Continuous (fun p : Tri × Tri => ∑ i, p.1 i) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst
    simp only [region,setOf_and]
    exact ((closed_bounds a b).preimage continuous_fst).inter
      ((isClosed_eq hsum continuous_const).inter
        ((isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const).inter
          ((isClosed_le (continuous_spread.comp continuous_snd) continuous_const).inter
            (hs.closed.preimage continuous_vec))))
  · rintro ⟨r,θ⟩ ⟨hb,hn,h0,hδ,_⟩
    change θ 0 = 0 at h0
    change spread θ ≤ δ at hδ
    refine ⟨⟨fun i => (B.pos hb i).le,B.le_one hb hn⟩,?_,?_⟩
    · intro i
      change -δ ≤ θ i
      linarith only [h0,hδ,sub_le_spread θ 0 i]
    · intro i
      change θ i ≤ δ
      linarith only [h0,hδ,sub_le_spread θ i 0]

theorem cosines_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : (d:ℝ)*δ < Real.pi / 2)
    {θ : Tri} (hθ : spread θ ≤ δ) (i : Fin 3) :
    Real.cos ((d:ℝ)*δ) ≤ cosines d θ i ∧ cosines d θ i ≤ 1 := by
  refine ⟨?_,Real.cos_le_one _⟩
  unfold cosines
  rw [← Real.cos_abs (beta d θ i)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [Real.pi_pos,hδ])
    ((abs_beta_le hd θ i).trans (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)))

end Levi.CP2.Jouanolou
