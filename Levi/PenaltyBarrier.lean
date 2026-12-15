import Levi.PenaltyData
import Levi.ApproxMean

/-!
# Uniform barriers for the penalized equations

Shift the lower and upper barriers away from zero by one. On the
part where the mask suppresses the exponential term, a single
constant bounding both Laplacians gives the required sign. The
additional positive parameter gives a strict gap on all of CP².
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Levi.FlowBox
open scoped ContDiff Manifold

private theorem penalty_lower {a p q e χ L ε : ℝ} (ha : a ≤ -1)
    (hp : -L ≤ p) (hL : 0 ≤ L) (hχ : χ ≤ 1) (hε : 0 < ε)
    (h : 0 ≤ χ * (p + q - e * Real.exp (2 * a))) :
    ε ≤ p + χ * q - χ * e * Real.exp (2 * a) - ((1 - χ) * L + ε) * a := by
  have hs := sub_nonneg.mpr hχ
  have hc := add_nonneg (mul_nonneg hs hL) hε.le
  linarith only [h,mul_le_mul_of_nonneg_left hp hs,mul_le_mul_of_nonneg_left ha hc]

private theorem penalty_upper {b p q e χ L ε : ℝ} (hb : 1 ≤ b)
    (hp : p ≤ L) (hL : 0 ≤ L) (hχ : χ ≤ 1) (hε : 0 < ε)
    (h : χ * (p + q - e * Real.exp (2 * b)) ≤ 0) :
    p + χ * q - χ * e * Real.exp (2 * b) - ((1 - χ) * L + ε) * b ≤ -ε := by
  have hs := sub_nonneg.mpr hχ
  have hc := add_nonneg (mul_nonneg hs hL) hε.le
  linarith only [h,mul_le_mul_of_nonneg_left hp hs,mul_le_mul_of_nonneg_left hb hc]

private theorem lap_bound {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x) :
    ∃ L : ℝ, ∀ x, |lap f x| ≤ L := by
  have h : Continuous (lap f) :=
    continuous_iff_continuousAt.mpr fun x => (lap_smooth (hf x)).continuousAt
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨L,fun x => by simpa only [Real.norm_eq_abs] using hL x (mem_univ x)⟩

/-- One smooth ordered pair works simultaneously for all masks and
all positive values of the penalty parameter. -/
theorem penalty_barriers {I : Type*} {B : Boxes P I} {K : Set P} (S : Initial B K)
    (hk : B.atlas.Witness K) :
    ∃ (a b : P → ℝ) (C L : ℝ), (∀ x, SmoothScalarAt a x) ∧
      (∀ x, SmoothScalarAt b x) ∧ 0 < C ∧ 0 ≤ L ∧
      (∀ x, -C ≤ a x ∧ a x ≤ b x ∧ b x ≤ C) ∧
      ∀ (χ : P → ℝ), Mask K χ → ∀ ε : ℝ, 0 < ε → ∀ x,
        ε ≤ lap a x + χ x * S.Q x - χ x * S.E x * Real.exp (2*a x) -
          ((1-χ x)*L+ε)*a x ∧
        lap b x + χ x * S.Q x - χ x * S.E x * Real.exp (2*b x) -
          ((1-χ x)*L+ε)*b x ≤ -ε := by
  obtain ⟨u,v,C,hu,hv,hC,hb,hlo,hhi⟩ := barriers S hk
  let a := fun x => u x - 1
  let b := fun x => v x - (-1)
  have h₁ (x : P) : SmoothScalarAt a x := (hu x).sub contMDiffAt_const
  have h₂ (x : P) : SmoothScalarAt b x := (hv x).sub contMDiffAt_const
  obtain ⟨A,hA⟩ := lap_bound h₁
  obtain ⟨D,hD⟩ := lap_bound h₂
  let L := max 0 (max A D)
  have hL : 0 ≤ L := le_max_left _ _
  have hA' : A ≤ L := (le_max_left A D).trans (le_max_right _ _)
  have hD' : D ≤ L := (le_max_right A D).trans (le_max_right _ _)
  refine ⟨a,b,C+1,L,h₁,h₂,by positivity,hL,?_,?_⟩
  · intro x
    obtain ⟨hx,hx',hy,hy'⟩ := hb x
    dsimp only [a,b]
    exact ⟨by linarith,by linarith,by linarith⟩
  intro χ hχ ε hε x
  obtain ⟨_,hx,hy,_⟩ := hb x
  obtain ⟨hχ₀,hχ₁⟩ := hχ.2.1 x
  constructor
  · have ha : a x ≤ -1 := by dsimp only [a]; linarith
    apply penalty_lower ha (abs_le.mp ((hA x).trans hA')).1 hL hχ₁ hε
    by_cases h : x ∈ K
    · rw [hχ.zero h,zero_mul]
    apply mul_nonneg hχ₀
    unfold a
    rw [lap_sub_const]
    exact (hlo x h).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (S.nonneg x h)) _)
  · have hb' : 1 ≤ b x := by dsimp only [b]; linarith
    apply penalty_upper hb' (abs_le.mp ((hD x).trans hD')).2 hL hχ₁ hε
    by_cases h : x ∈ K
    · rw [hχ.zero h,zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hχ₀
    unfold b
    rw [lap_sub_const]
    refine le_trans ?_ (hhi x h)
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (S.nonneg x h)) _

end Levi.CP2.ConeMetric
