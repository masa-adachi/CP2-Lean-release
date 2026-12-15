import Levi.TenDilation

/-! # Independent blocks of dilated functions in the absence of rationality -/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

open DiscCover
variable {I : Type} [Fintype I] {r : ℝ} {f : D₂ → ℂ} {n : ℕ} {S : Set ℂ}

def join (g : I → D₂ → ℂ) (f : D₂ → ℂ) (n : ℕ) (t : ℂ) :
    I ⊕ Grid n → D₂ → ℂ :=
  Sum.elim g (fun k z => grid k z * f (t • z))

/-- A nontrivial relation can be evaluated at a nonzero scale, even if
the only witness initially given is at the center. -/
private theorem nonzero_scale {J : Type} {a : J → ℂ → ℂ}
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 2))
    (hn : ∃ i t, t ∈ ball (0:ℂ) 2 ∧ a i t ≠ 0) :
    ∃ t ∈ ball (0:ℂ) 2, t ≠ 0 ∧ ∃ i, a i t ≠ 0 := by
  obtain ⟨i,t,ht,hi⟩ := hn
  by_cases h : t = 0
  · subst t
    have hne : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
    have hnear := (isOpen_ball.eventually_mem ht).and ((ha i 0 ht).continuousAt.eventually_ne hi)
    obtain ⟨s,hs,hball,hval⟩ := (hne.and (eventually_nhdsWithin_of_eventually_nhds hnear)).exists
    exact ⟨s,hball,hs,i,hval⟩
  · exact ⟨t,ht,h,i,hi⟩

/-- Separate a relation into its old and new columns. Independence of
the old columns forces a nonzero denominator at the chosen scale. The
Taylor argument then makes the other side of the relation polynomial. -/
private theorem use_relation (hr : 0 < r)
    (hf : ∀ z ∈ ball (0:D₂) (2*r), DifferentiableAt ℂ f z)
    {g : I → D₂ → ℂ} (hg : Independent r g)
    (a : I ⊕ Grid n → ℂ → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 2))
    (hn : ∃ i t, t ∈ ball (0:ℂ) 2 ∧ a i t ≠ 0)
    (he : ∀ z ∈ ball (0:D₂) r, ∀ t ∈ ball (0:ℂ) 2,
      ∑ i, a i t * join g f n t i z = 0) : RationalOn r f := by
  let A := fun i t => -a (.inl i) t
  let B := fun k t => a (.inr k) t
  let H := fun (z : D₂) (t : ℂ) => ∑ k, B k t * (grid k z * f (t • z))
  have hid (z) (hz : z ∈ ball (0:D₂) r) (t) (ht : t ∈ ball (0:ℂ) 2) :
      ∑ i, A i t * g i z = H z t := by
    have h := he z hz t ht
    rw [Fintype.sum_sum_type] at h
    simp only [A,neg_mul,Finset.sum_neg_distrib]
    exact (neg_eq_of_add_eq_zero_right h)
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  obtain ⟨t,ht,ht0,j,hjt⟩ := nonzero_scale ha hn
  have hB : ∃ k, B k t ≠ 0 := by
    by_contra! hz
    have hz' (i) := hg (fun i => A i t) (fun z h => by
      rw [hid z h t ht]; simp [H,hz]) i
    cases j with
    | inl i => exact hjt (neg_eq_zero.mp (hz' i))
    | inr k => exact hjt (hz k)
  have hT : TaylorPoly (fun z t => f (t • z)) :=
    radial_taylor ((isOpen_ball.eventually_mem (mem_ball_self (show 0 < 2*r by positivity))).mono hf)
  have hH : TaylorPoly H :=
    TaylorPoly.sum (v := fun k z t => B k t * (grid k z * f (t • z))) Finset.univ fun k =>
      (TaylorPoly.scalar (ha (.inr k) _ h0)).mul ((TaylorPoly.fixed (grid_poly k)).mul hT)
  obtain ⟨p,hp,he'⟩ := polynomial_values g A (fun i t ht => (ha (.inl i) t ht).neg)
    hH hid ht
  have hq : Poly (fun z => ∑ k, B k t * grid k z) :=
    Poly.sum (f := fun k z => B k t * grid k z) Finset.univ fun k =>
      (Poly.const _).mul (grid_poly k)
  apply rational_of_dilate hr ht ht0 hp hq _ (grid_nontrivial hr hB)
  intro z hz
  rw [he' z hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem enlarge (hr : 0 < r) (hf : ∀ z ∈ ball (0:D₂) (2*r), DifferentiableAt ℂ f z)
    (h : ¬ RationalOn r f) (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ ball 0 2)
    {g : I → D₂ → ℂ} (hg : Independent r g) (n : ℕ) :
    ∃ t ∈ S, Independent r (join g f n t) := by
  by_contra! hno
  let F (i : I ⊕ Grid n) (z : ↥(ball (0:D₂) r)) (t : ℂ) := join g f n t i z.val
  have hF : ∀ i z, AnalyticOnNhd ℂ (F i z) (ball 0 2) := by
    rintro (i|k) z t ht
    · exact analyticAt_const
    · exact analyticAt_const.mul (radial_analytic hr hf z.property t ht)
  have hd : ∀ t ∈ S, ∃ b : I ⊕ Grid n → ℂ, (∃ i, b i ≠ 0) ∧
      ∀ z, ∑ i, b i * F i z t = 0 := by
    intro t ht
    have h' := hno t ht
    unfold Independent at h'
    push_neg at h'
    obtain ⟨a,hz,ha⟩ := h'
    exact ⟨a,ha,fun z => hz _ z.property⟩
  obtain ⟨a,ha,hn',he⟩ := analytic_dependence F hF ho hn hs hd
  exact h (use_relation hr hf hg a ha hn' (fun z hz => he ⟨z,hz⟩))

def blocks {m : ℕ} (f : D₂ → ℂ) (n : ℕ) (t : Fin m → ℂ) (k : Fin m × Grid n) (z : D₂) :=
  grid k.2 z * f (t k.1 • z)

/-- Adding a block uses a sum of index types, while a tuple of scales
uses a product. Reindex once so the induction can work with either. -/
private theorem independent_cons {m : ℕ} {t : Fin m → ℂ} {u : ℂ}
    (hg : Independent r (join (blocks f n t) f n u)) :
    Independent r (blocks f n (Fin.cons u t)) := by
  intro a ha
  let b : (Fin m × Grid n) ⊕ Grid n → ℂ :=
    Sum.elim (fun k => a (k.1.succ,k.2)) (fun k => a (0,k))
  have hb : ∀ z ∈ ball (0:D₂) r, ∑ i, b i * join (blocks f n t) f n u i z = 0 := by
    intro z hz
    have he := ha z hz
    rw [Fintype.sum_prod_type,Fin.sum_univ_succ] at he
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
    simpa only [b,join,Sum.elim_inl,Sum.elim_inr,blocks,Fin.cons_zero,Fin.cons_succ] using he
  rintro ⟨i,k⟩
  cases i using Fin.cases with
  | zero => exact hg b hb (.inr k)
  | succ j => exact hg b hb (.inl (j,k))

/-- A nonrational function admits arbitrarily many independent blocks
of dilates, with each scale chosen in the prescribed open set. -/
theorem many_blocks (hr : 0 < r) (hf : ∀ z ∈ ball (0:D₂) (2*r), DifferentiableAt ℂ f z)
    (h : ¬ RationalOn r f) (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ ball 0 2)
    (n m : ℕ) :
    ∃ t : Fin m → ℂ, (∀ j, t j ∈ S) ∧ Independent r (blocks f n t) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun _ _ i => Fin.elim0 i.1⟩
  | succ m ih =>
    obtain ⟨t,ht,hi⟩ := ih
    obtain ⟨u,hu,hg⟩ := enlarge hr hf h ho hn hs hi n
    refine ⟨Fin.cons u t,?_,independent_cons hg⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using hu
    | succ k => simpa using ht k

end Levi.CP2.Ten
