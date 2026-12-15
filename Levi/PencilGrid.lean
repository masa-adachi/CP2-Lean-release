import Levi.PencilFlux

/-!
# Counting the squares that meet a critical value

For mesh h a ball of radius h can touch at most 25 closed grid squares.
Counting a square more than once only increases the upper bound. In
particular there is no restriction on how the arcs meet one another.
-/

noncomputable section
namespace Levi.ConePencil
open Finset

private def nearRows (n : ℕ) (x h u : ℝ) : Finset ℕ :=
  (range n).filter fun i => |x + i*h - u| ≤ 2*h

private theorem nearRows_card (n : ℕ) (x u : ℝ) {h : ℝ} (hh : 0 < h) :
    (nearRows n x h u).card ≤ 5 := by
  let s := nearRows n x h u
  rcases s.eq_empty_or_nonempty with he|he
  · change s.card ≤ 5
    simp [he]
  let m := s.min' he
  have hm := abs_le.mp (mem_filter.mp (s.min'_mem he)).2
  have sub : s ⊆ Icc m (m+4) := by
    intro i hi
    refine mem_Icc.mpr ⟨s.min'_le _ hi, ?_⟩
    have h₁ := abs_le.mp (mem_filter.mp hi).2
    have h₂ : (i:ℝ) ≤ (m:ℝ) + 4 := by
      apply le_of_mul_le_mul_right _ hh
      dsimp [m]
      linarith
    exact_mod_cast h₂
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

/-- A finite family of mesh balls covering K gives a finite list of exceptional
squares. All squares outside this list are disjoint from K, even at corners. -/
theorem cover_grid {K : Set ℂ} {s : Finset ℂ} {h : ℝ} (hh : 0 < h)
    (hs : ∀ z ∈ K, ∃ w ∈ s, dist z w ≤ h) (x y : ℝ) (n : ℕ) :
    ∃ t : Finset (ℕ × ℕ), t ⊆ range n ×ˢ range n ∧ t.card ≤ s.card * 25 ∧
      ∀ p ∈ range n ×ˢ range n, p ∉ t → ∀ z,
        inSquare (x + p.1*h) (y + p.2*h) h z → z ∉ K := by
  let boxes := fun w : ℂ => nearRows n x h w.re ×ˢ nearRows n y h w.im
  refine ⟨s.biUnion boxes, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hw
    exact mem_product.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hj).1⟩
  · apply card_biUnion_le_card_mul
    intro w _
    dsimp [boxes]
    rw [card_product]
    exact Nat.mul_le_mul (nearRows_card _ _ _ hh) (nearRows_card _ _ _ hh)
  · intro p hp hn z hz hk
    obtain ⟨w,hw,hd⟩ := hs z hk
    apply hn
    refine mem_biUnion.mpr ⟨w,hw,mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,?_⟩,
      mem_filter.mpr ⟨(mem_product.mp hp).2,?_⟩⟩⟩
    · rw [dist_eq_norm] at hd
      have ha := abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans hd)
      rw [Complex.sub_re] at ha
      exact abs_le.mpr (by constructor <;> linarith [hz.1.1,hz.1.2])
    · rw [dist_eq_norm] at hd
      have ha := abs_le.mp ((Complex.abs_im_le_norm (z-w)).trans hd)
      rw [Complex.sub_im] at ha
      exact abs_le.mpr (by constructor <;> linarith [hz.2.1,hz.2.2])

theorem inSquare.dist_le {x y h : ℝ} {z w : ℂ} (hz : inSquare x y h z)
    (hw : inSquare x y h w) : dist z w ≤ 2*h := by
  rw [dist_eq_norm, two_mul]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact add_le_add (abs_le.mpr (by constructor <;> linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2]))
    (abs_le.mpr (by constructor <;> linarith [hz.2.1,hz.2.2,hw.2.1,hw.2.2]))

theorem inSquare.grid {n : ℕ} {x y h : ℝ} {p : ℕ × ℕ} {z : ℂ}
    (hz : inSquare (x + p.1*h) (y + p.2*h) h z)
    (hp : p ∈ range n ×ˢ range n) (hh : 0 < h) :
    inSquare x y (n*h) z := by
  have step {i : ℕ} (hi : i ∈ range n) : (i:ℝ)*h + h ≤ n*h := by
    have hn : (i:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hn hh.le
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  exact ⟨⟨(le_add_of_nonneg_right (by positivity)).trans hz.1.1, by linarith [hz.1.2,step hi]⟩,
    ⟨(le_add_of_nonneg_right (by positivity)).trans hz.2.1, by linarith [hz.2.2,step hj]⟩⟩

theorem compact_square (x y h : ℝ) : IsCompact {z | inSquare x y h z} := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have he : {z | inSquare x y h z} = e '' Set.Icc (x,y) (x+h,y+h) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re,z.im), ⟨⟨hz.1.1,hz.2.1⟩,⟨hz.1.2,hz.2.2⟩⟩, rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨hp.1.1,hp.2.1⟩,⟨hp.1.2,hp.2.2⟩⟩
  rw [he]
  exact isCompact_Icc.image e.continuous

end Levi.ConePencil
