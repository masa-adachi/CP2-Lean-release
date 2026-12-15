import Levi.JBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases

/-!
# A compact radial region with inward velocities

On the simplex of normalised moduli, bound both each modulus and each
consecutive pair away from zero. A small pair has a large successor.
Once pairs are bounded away from zero, a small singleton has a large
successor too. The resulting inequalities persist along any local curve
with the prescribed velocity, without integrating a flow.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology

def cosines (d : ℕ) (θ : Tri) : Tri := fun i => Real.cos (beta d θ i)

def radial (d : ℕ) (r k : Tri) (i : Fin 3) : ℝ :=
  r (i+1)^d * k i - r i * ∑ j, r (j+1)^d * k j

def Bounds (a b : ℝ) (r : Tri) : Prop := ∀ i, a ≤ r i ∧ b ≤ r i + r (i+1)

structure Barrier (d : ℕ) (c a b : ℝ) : Prop where
  cpos : 0 < c
  apos : 0 < a
  bpos : 0 < b
  smallB : b < 1/2
  smallA : a < b/2
  pair : 3 * b < (1/2 : ℝ)^d * c
  single : 3 * a < (b/2)^d * c

theorem exists_barrier (d : ℕ) {c : ℝ} (hc : 0 < c) {r : Tri} (hr : ∀ i, 0 < r i) :
    ∃ a b, Barrier d c a b ∧ Bounds a b r := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨b,hb,hb'⟩ := exists_between
    (show 0 < min (r i) (min (1/2) ((1/2 : ℝ)^d * c / 3)) from
      lt_min (hr i) (lt_min (by norm_num) (by positivity)))
  obtain ⟨a,ha,ha'⟩ := exists_between
    (show 0 < min (b/2) ((b/2)^d * c / 3) from lt_min (by positivity) (by positivity))
  obtain ⟨hbr,hb''⟩ := lt_min_iff.mp hb'
  obtain ⟨hb1,hb2⟩ := lt_min_iff.mp hb''
  obtain ⟨ha1,ha2⟩ := lt_min_iff.mp ha'
  refine ⟨a,b,⟨hc,ha,hb,hb1,ha1,by linarith only [hb2],by linarith only [ha2]⟩,?_⟩
  intro j
  have hj := hi j (Finset.mem_univ _)
  constructor
  · linarith only [hj,hbr,ha1,hb]
  · linarith only [hj,hbr,hr (j+1)]

theorem closed_bounds (a b : ℝ) : IsClosed {r : Tri | Bounds a b r} := by
  simp only [Bounds,setOf_forall,setOf_and]
  apply isClosed_iInter
  intro i
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const ((continuous_apply i).add (continuous_apply (i+1))))

variable {d : ℕ} {c a b : ℝ} {r k : Tri}

theorem Barrier.pos (B : Barrier d c a b) (hr : Bounds a b r) (i : Fin 3) : 0 < r i :=
  B.apos.trans_le (hr i).1

theorem Barrier.le_one (B : Barrier d c a b) (hr : Bounds a b r)
    (hs : ∑ i, r i = 1) (i : Fin 3) : r i ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (f := r) (fun j _ => (B.pos hr j).le) (Finset.mem_univ i)

theorem Barrier.inward (B : Barrier d c a b) (hr : Bounds a b r)
    (hs : ∑ i, r i = 1) (hk : ∀ i, c ≤ k i ∧ k i ≤ 1) (i : Fin 3) :
    (r i = a → 0 < radial d r k i) ∧
    (r i + r (i+1) = b → 0 < radial d r k i + radial d r k (i+1)) := by
  let f := fun j : Fin 3 => r (j+1)^d * k j
  have h0 (j : Fin 3) : 0 ≤ f j :=
    mul_nonneg (pow_nonneg (B.pos hr _).le _) (B.cpos.le.trans (hk j).1)
  have h1 (j : Fin 3) : f j ≤ 1 := by
    exact (mul_le_of_le_one_right (pow_nonneg (B.pos hr _).le _) (hk j).2).trans
      (pow_le_one₀ (B.pos hr _).le (B.le_one hr hs _))
  have h3 : ∑ j, f j ≤ 3 := by
    rw [Fin.sum_univ_three]
    linarith only [h1 0,h1 1,h1 2]
  have low (j : Fin 3) (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ r (j+1)) : x ^ d * c ≤ f j :=
    mul_le_mul (pow_le_pow_left₀ hx hle d) (hk j).1 B.cpos.le
      (pow_nonneg (B.pos hr _).le _)
  constructor
  · intro ha
    have h2 := low i (b/2) (by linarith [B.bpos]) (by linarith [(hr i).2,B.smallA])
    change 0 < f i - r i * ∑ j, f j
    rw [ha]
    linarith only [B.single,h2,mul_le_mul_of_nonneg_left h3 B.apos.le]
  · intro hb
    have he : r i + r (i+1) + r (i+1+1) = 1 := by
      rw [Fin.sum_univ_three] at hs
      fin_cases i
      · exact hs
      · change r 1 + r 2 + r 0 = 1
        linarith
      · change r 2 + r 0 + r 1 = 1
        linarith
    have h2 := low (i+1) (1/2) (by norm_num) (by linarith only [hb,he,B.smallB])
    change 0 < (f i - r i * ∑ j, f j) + (f (i+1) - r (i+1) * ∑ j, f j)
    have h4 := mul_le_mul_of_nonneg_left h3 B.bpos.le
    rw [← hb] at h4
    linarith only [B.pair,h2,h0 i,h4,hb]

private theorem lower_eventually {f : ℝ → ℝ} {v l : ℝ}
    (hd : HasDerivAt f v 0) (hl : l ≤ f 0) (hin : f 0 = l → 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), l ≤ f t := by
  rcases hl.eq_or_lt with he|hlt
  · have hp := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (hin he.symm))
    filter_upwards [hp,self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, smul_eq_mul] at ht
    rw [he]
    exact (sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (mem_Ioi.mp ht0).le))).le
  · exact ((hd.continuousAt.tendsto.eventually (lt_mem_nhds hlt)).filter_mono
      nhdsWithin_le_nhds).mono (fun _ h => h.le)

theorem Barrier.eventually_bounds (B : Barrier d c a b) (hr : Bounds a b r)
    (hs : ∑ i, r i = 1) (hk : ∀ i, c ≤ k i ∧ k i ≤ 1)
    {R : ℝ → Tri} (he : R 0 = r)
    (hd : ∀ i, HasDerivAt (fun t => R t i) (radial d r k i) 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Bounds a b (R t) := by
  unfold Bounds
  apply eventually_all.mpr
  intro i
  have hi := B.inward hr hs hk i
  apply Eventually.and
  · exact lower_eventually (hd i) (by simpa only [he] using (hr i).1)
      (by simpa only [he] using hi.1)
  · exact lower_eventually ((hd i).add (hd (i+1))) (by simpa only [he] using (hr i).2)
      (by simpa only [he] using hi.2)

/-- Derivative after fixing the sum of the radii to one. -/
theorem hasDeriv_normalized {R : ℝ → Tri} (hs : ∑ i, r i = 1)
    (he : R 0 = r) (hd : ∀ i, HasDerivAt (fun t => R t i) (r (i+1)^d * k i) 0)
    (i : Fin 3) : HasDerivAt (fun t => R t i / ∑ j, R t j) (radial d r k i) 0 := by
  have hd' : HasDerivAt (fun t => ∑ j, R t j) (∑ j, r (j+1)^d * k j) 0 := by
    simp only [Fin.sum_univ_three]
    exact ((hd 0).add (hd 1)).add (hd 2)
  have h0 : (∑ j, R 0 j) ≠ 0 := by rw [he,hs]; exact one_ne_zero
  simpa only [he,hs,mul_one,one_pow,div_one,radial] using (hd i).div hd' h0

end Levi.CP2.Jouanolou
