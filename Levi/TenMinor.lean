import Levi.TenMinorTaylor
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Ring

/-!
# Holomorphic dependence from pointwise relations on an open patch

Eliminate one column at a time using a nonvanishing evaluation as a
pivot. The induction shrinks the patch but produces coefficients on the
whole connected parameter domain. No division by a function is needed
in the lifting step, so zeros of the pivot do not introduce poles.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology

variable {X I : Type}

private theorem cross_sum (s : Finset I) (b : I → ℂ) (u v : I → ℂ) (p q : ℂ) :
    ∑ j ∈ s, b j * (p * u j - v j * q) =
      p * (∑ j ∈ s, b j * u j) - (∑ j ∈ s, b j * v j) * q := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The analytic relation can be chosen nonzero somewhere on the original
open patch. This stronger conclusion allows each successive lifting step
to multiply by a pivot known to be nonzero only on a smaller patch. -/
private theorem finite_dependence {D : Set ℂ} (hc : IsPreconnected D)
    (s : Finset I) (f : I → X → ℂ → ℂ)
    (hf : ∀ i x, AnalyticOnNhd ℂ (f i x) D)
    {S : Set ℂ} (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ D)
    (hd : ∀ t ∈ S, ∃ b : I → ℂ, (∃ i ∈ s, b i ≠ 0) ∧ ∀ x, ∑ i ∈ s, b i * f i x t = 0) :
    ∃ a : I → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) D) ∧
      (∃ i ∈ s, ∃ t ∈ S, a i t ≠ 0) ∧ ∀ x t, t ∈ D → ∑ i ∈ s, a i t * f i x t = 0 := by
  classical
  induction s using Finset.induction_on generalizing f S with
  | empty =>
    obtain ⟨t,ht⟩ := hn
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hd t ht
    simp at hi
  | @insert i s hi ih =>
    by_cases hex : ∃ x t, t ∈ S ∧ f i x t ≠ 0
    · obtain ⟨x₀,t₀,ht₀,hp⟩ := hex
      let T := {t | t ∈ S ∧ f i x₀ t ≠ 0}
      have hT : IsOpen T := by
        apply isOpen_iff_mem_nhds.mpr
        rintro t ⟨ht,hne⟩
        exact inter_mem (ho.mem_nhds ht) ((hf i x₀ t (hs ht)).continuousAt.eventually_ne hne)
      let g := fun j x t => f i x₀ t * f j x t - f j x₀ t * f i x t
      have hg : ∀ j x, AnalyticOnNhd ℂ (g j x) D :=
        fun j x t ht => ((hf i x₀ t ht).mul (hf j x t ht)).sub
          ((hf j x₀ t ht).mul (hf i x t ht))
      have hrel : ∀ t ∈ T, ∃ b : I → ℂ, (∃ j ∈ s, b j ≠ 0) ∧
          ∀ x, ∑ j ∈ s, b j * g j x t = 0 := by
        rintro t ⟨ht,hne⟩
        obtain ⟨b,⟨j,hj,hbj⟩,hb⟩ := hd t ht
        simp only [Finset.sum_insert hi] at hb
        refine ⟨b,?_,?_⟩
        · apply Classical.byContradiction
          intro hh
          have hz (k : I) (hk : k ∈ s) : b k = 0 :=
            by_contra fun h => hh ⟨k,hk,h⟩
          have h0 : b i * f i x₀ t = 0 := by
            have hu : ∑ k ∈ s, b k * f k x₀ t = 0 := Finset.sum_eq_zero fun k hk =>
              by rw [hz k hk,zero_mul]
            simpa only [hu,add_zero] using hb x₀
          rcases Finset.mem_insert.mp hj with h | h
          · exact hbj (h.symm ▸ (mul_eq_zero.mp h0).resolve_right hne)
          · exact hbj (hz _ h)
        · intro x
          unfold g
          rw [cross_sum s b (fun j => f j x t) (fun j => f j x₀ t)]
          rw [eq_neg_of_add_eq_zero_right (hb x),eq_neg_of_add_eq_zero_right (hb x₀)]
          ring
      obtain ⟨b,hb,⟨j,hj,t,ht,hbt⟩,hz⟩ :=
        ih g hg hT ⟨t₀,ht₀,hp⟩ (fun _ h => hs h.1) hrel
      let a : I → ℂ → ℂ := fun k u => if k = i then -(∑ l ∈ s, b l u * f l x₀ u)
        else b k u * f i x₀ u
      have ha (k : I) (hk : k ∈ s) (u : ℂ) : a k u = b k u * f i x₀ u :=
        if_neg (show k ≠ i from fun h => hi (h ▸ hk))
      refine ⟨a,?_,⟨j,Finset.mem_insert_of_mem hj,t,ht.1,?_⟩,?_⟩
      · intro k u hu
        by_cases he : k = i
        · simp only [a,he,if_true]
          exact (s.analyticAt_sum (f := fun l w => b l w * f l x₀ w)
            (fun l _ => (hb l u hu).mul (hf l x₀ u hu))).neg
        · simp only [a,he,if_false]
          exact (hb k u hu).mul (hf i x₀ u hu)
      · rw [ha _ hj]
        exact mul_ne_zero hbt ht.2
      · intro x u hu
        have h1 : ∑ k ∈ s, a k u * f k x u =
            f i x₀ u * ∑ k ∈ s, b k u * f k x u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk => by rw [ha k hk]; ring
        have h2 := hz x u hu
        unfold g at h2
        rw [cross_sum s (fun j => b j u) (fun j => f j x u) (fun j => f j x₀ u)] at h2
        rw [Finset.sum_insert hi,h1,show a i u = -(∑ l ∈ s, b l u * f l x₀ u) from if_pos rfl,
          neg_mul,add_comm,← sub_eq_add_neg]
        exact h2
    · obtain ⟨t₀,ht₀⟩ := hn
      have hz (x : X) : EqOn (f i x) (fun _ => 0) D := by
        apply (hf i x).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc (hs ht₀)
        filter_upwards [ho.mem_nhds ht₀] with t ht
        exact by_contra fun h => hex ⟨x,t,ht,h⟩
      let a : I → ℂ → ℂ := fun k _ => if k = i then 1 else 0
      refine ⟨a,fun _ => analyticOnNhd_const,⟨i,Finset.mem_insert_self _ _,t₀,ht₀,by simp [a]⟩,?_⟩
      intro x t ht
      rw [Finset.sum_insert hi,show f i x t = 0 from hz x ht,mul_zero,zero_add]
      exact Finset.sum_eq_zero fun k hk => by
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        simp [a,hki]

theorem analytic_dependence {X I : Type} [Fintype I] (f : I → X → ℂ → ℂ)
    (hf : ∀ i x, AnalyticOnNhd ℂ (f i x) (ball 0 2))
    {S : Set ℂ} (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ ball 0 2)
    (hd : ∀ t ∈ S, ∃ b : I → ℂ, (∃ i, b i ≠ 0) ∧ ∀ x, ∑ i, b i * f i x t = 0) :
    ∃ a : I → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) (ball 0 2)) ∧
      (∃ i t, t ∈ ball (0:ℂ) 2 ∧ a i t ≠ 0) ∧
      ∀ x t, t ∈ ball (0:ℂ) 2 → ∑ i, a i t * f i x t = 0 := by
  obtain ⟨a,ha,⟨i,_,t,ht,hat⟩,he⟩ := finite_dependence (convex_ball _ _).isPreconnected
    Finset.univ f hf ho hn hs (by simpa only [Finset.mem_univ,true_and] using hd)
  exact ⟨a,ha,⟨i,t,hs ht,hat⟩,he⟩

end Levi.CP2.Ten
