import Levi.NonlinearApprox

/-!
# Semilinear approximation between two strict barriers

Clamping the scalar argument extends the nonlinearity to the whole
real axis with the same Lipschitz constant. The residual lies within
the two barrier margins. Shifted comparison on the compact plane puts
the smooth approximation in the original interval at every point.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set

private theorem clamp_dist (a b s t : ℝ) :
    |max a (min s b) - max a (min t b)| ≤ |s - t| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simp) ?_
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le le_rfl (by simp)

private theorem clamped_regular {u : P → ℝ} (hu : ∀ x, SmoothScalarAt u x) :
    DirRegular univ u :=
  ⟨continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt,fun x _ => hu x⟩

theorem clamped_approx {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hrk : r < k)
    (H : P → ℝ → ℝ) (hc : ∀ u : P → ℝ, Continuous u → Continuous (fun x => H x (u x)))
    {a b : P → ℝ} (ha : ∀ x, SmoothScalarAt a x) (hb : ∀ x, SmoothScalarAt b x)
    (hab : ∀ x, a x ≤ b x)
    (hl : ∀ x s t, a x ≤ s → s ≤ t → t ≤ b x →
      H x s ≤ H x t ∧ H x t - H x s ≤ r * (t - s))
    (ε : ℝ) (he : 0 < ε) (hlo : ∀ x, -lap a x + k * a x + ε ≤ H x (a x))
    (hhi : ∀ x, H x (b x) + ε ≤ -lap b x + k * b x) :
    ∃ ψ : P → ℝ, (∀ x, SmoothScalarAt ψ x) ∧
      ∀ x, a x ≤ ψ x ∧ ψ x ≤ b x ∧ |-lap ψ x + k * ψ x - H x (ψ x)| < ε := by
  let c (x : P) (s : ℝ) := max (a x) (min s (b x))
  let G (x : P) (s : ℝ) := H x (c x s)
  have c₁ (x s) : a x ≤ c x s := le_max_left _ _
  have c₂ (x s) : c x s ≤ b x := max_le (hab x) (min_le_right _ _)
  have hG : ∀ u : P → ℝ, Continuous u → Continuous (fun x => G x (u x)) := by
    intro u hu
    exact hc (fun x => c x (u x))
      ((clamped_regular ha).1.max (hu.min (clamped_regular hb).1))
  have hL (x : P) (s t : ℝ) : |G x s - G x t| ≤ r * |s - t| := by
    have hordered (v w : ℝ) (hvw : v ≤ w) : |G x w - G x v| ≤ r * |w - v| := by
      have hcw : c x v ≤ c x w := max_le_max le_rfl (min_le_min hvw le_rfl)
      obtain ⟨hmono,hbound⟩ := hl x _ _ (c₁ x v) hcw (c₂ x w)
      unfold G
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      exact hbound.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (clamp_dist (a x) (b x) w v)) hr)
    rcases le_total t s with hts | hst
    · exact hordered t s hts
    · rw [abs_sub_comm,abs_sub_comm s t]
      exact hordered s t hst
  obtain ⟨ψ,hψ,hres⟩ := nonlinear_approx hk hr hrk G hG hL he
  have hlo' : a ≤ ψ := by
    refine lap_max.compare hk (clamped_regular ha) (clamped_regular hψ)
      (fun x hx => (hx (mem_univ x)).elim) ?_
    intro x _
    have h : H x (a x) ≤ G x (ψ x) := (hl x _ _ le_rfl (c₁ x _) (c₂ x _)).1
    linarith only [hlo x,h,(abs_lt.mp (hres x)).1]
  have hhi' : ψ ≤ b := by
    refine lap_max.compare hk (clamped_regular hψ) (clamped_regular hb)
      (fun x hx => (hx (mem_univ x)).elim) ?_
    intro x _
    have h : G x (ψ x) ≤ H x (b x) := (hl x _ _ (c₁ x _) (c₂ x _) le_rfl).1
    linarith only [hhi x,h,(abs_lt.mp (hres x)).2]
  refine ⟨ψ,hψ,fun x => ⟨hlo' x,hhi' x,?_⟩⟩
  simpa only [G,c,min_eq_left (hhi' x),max_eq_right (hlo' x)] using hres x

end Levi.CP2.ConeMetric
