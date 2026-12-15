import Levi.BundleWedge
import Levi.BundleDet
import Levi.BundleRegular

/-!
# Gluing the coefficient of a wedge of two exterior derivatives

In each affine chart, divide the coefficient in the complex orientation by
the positive Fubini–Study density. Both transform by the same factor on
a cyclic chart overlap. In dimension two these overlaps suffice for every
pair of affine charts.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox
open scoped ContDiff

variable {a b : One Vec}

private theorem dOne_continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : One X} (hu : ContDiff ℝ ∞ u) : Continuous (dOne u) := by
  have hd := hu.continuous_fderiv (by simp)
  exact hd.sub ((ContinuousLinearMap.flipₗᵢ ℝ X X ℂ).continuous.comp hd)

private theorem wedge_continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A D : X → Two X} (ha : Continuous A) (hd : Continuous D) (u v w y : X) :
    Continuous (fun z => wedge (A z) (D z) u v w y) := by
  have p (x₁ x₂ x₃ x₄ : X) :
      Continuous (fun z => A z x₁ x₂ * D z x₃ x₄) :=
    ((ha.clm_apply continuous_const).clm_apply continuous_const).mul
      ((hd.clm_apply continuous_const).clm_apply continuous_const)
  exact (((((p u v w y).sub (p u w v y)).add (p u y v w)).add
    (p w y u v)).sub (p v y u w)).add (p v w u y)

theorem topPair_continuous {u v : One PlanePair}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : Continuous (topPair u v) :=
  (Complex.continuous_re.comp (wedge_continuous (dOne_continuous hu) (dOne_continuous hv)
    (1,0) (Complex.I,0) (0,1) (0,Complex.I))).neg

private theorem density_change (z : PlanePair) (hz : z.1 ≠ 0) :
    (‖z.1‖ ^ 6)⁻¹ * chartDensity (rotateCoord z) = chartDensity z := by
  have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he : 1 + ‖z.2 / z.1‖^2 + ‖(1 : ℂ) / z.1‖^2 =
      (1 + ‖z.1‖^2 + ‖z.2‖^2) / ‖z.1‖^2 := by
    rw [norm_div,norm_div,norm_one]
    field_simp
    ring
  simp only [chartDensity,rotateCoord,he,div_pow,← pow_mul]
  rw [← mul_inv, mul_div_cancel₀ _ (pow_ne_zero _ hn)]

private theorem chart_change (i : Fin 3) (x : P) (hi : x ∈ (chart i).source)
    (hj : x ∈ (chart (i+1)).source) :
    (chart i x).1 ≠ 0 ∧ chart (i+1) x = rotateCoord (chart i x) := by
  have hm : mk (rep i (chart i x)) (rep_ne i (chart i x)) = x := (chart i).left_inv hi
  have hc := (chart_mem_iff (i := i+1) (rep_ne i (chart i x)))
  rw [hm,rep_first] at hc
  refine ⟨hc.mp hj,?_⟩
  have hr := chart_mk (i+1) (rep_ne i (chart i x))
  rw [hm,show i+1+1 = i+2 by ring,
    show i+1+2 = i from (show ∀ j : Fin 3, j+1+2 = j by decide) i,
    rep_self,rep_first,rep_second] at hr
  exact hr

private theorem dOne_skew {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : One X) (z x y : X) : dOne u z x y = -dOne u z y x := by
  simp only [dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,neg_sub]

private def coefficient (a b : One Vec) (i : Fin 3) (z : PlanePair) : ℝ :=
  topPair (chartForm a i) (chartForm b i) z / chartDensity z

private theorem coeff_step
    (ca : Compatible a) (cb : Compatible b) (i : Fin 3) (x : P)
    (hi : x ∈ (chart i).source) (hj : x ∈ (chart (i+1)).source) :
    coefficient a b i (chart i x) = coefficient a b (i+1) (chart (i+1) x) := by
  obtain ⟨hz,he⟩ := chart_change i x hi hj
  rw [he]
  set z := chart i x
  have ht : top (dOne (chartForm a i) z) (dOne (chartForm b i) z) =
      (↑(‖z.1‖ ^ (6:ℕ)) : ℂ)⁻¹ *
        top (dOne (chartForm a (i+1)) (rotateCoord z)) (dOne (chartForm b (i+1)) (rotateCoord z)) := by
    refine Eq.trans ?_ (rotate_wedge _ _ (dOne_skew _ _) (dOne_skew _ _) hz)
    simp only [top,wedge,ca i z hz,cb i z hz]
  unfold coefficient topPair
  rw [ht,← Complex.ofReal_inv,Complex.re_ofReal_mul,← mul_neg,← density_change z hz,
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))]

theorem glued_exists
    (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b) (ca : Compatible a) (cb : Compatible b) :
    ∃ f : P → ℝ, Continuous f ∧ Glued a b f := by
  have overlap (x : P) (i j : Fin 3) (hi : x ∈ (chart i).source) (hj : x ∈ (chart j).source) :
      coefficient a b i (chart i x) = coefficient a b j (chart j x) := by
    rcases (show ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ i = j+1 by decide) i j with rfl|rfl|rfl
    · rfl
    · exact coeff_step ca cb i x hi hj
    · exact (coeff_step ca cb j x hj hi).symm
  choose j hj using chart_cover
  let f (x : P) := coefficient a b (j x) (chart (j x) x)
  have hf (x : P) (i : Fin 3) (hi : x ∈ (chart i).source) :
      coefficient a b i (chart i x) = f x := overlap x i (j x) hi (hj x)
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := chart_cover x
    have hc : Continuous (coefficient a b i) :=
      (topPair_continuous (chartForm_smooth ha i) (chartForm_smooth hb i)).div
        chartDensity_continuous (fun z => (chartDensity_pos z).ne')
    apply (hc.continuousAt.comp ((chart i).continuousAt hi)).congr
    filter_upwards [(chart i).open_source.mem_nhds hi] with y hy
    exact hf y i hy
  · intro i z
    have hz : z ∈ (chart i).target := mem_univ _
    have eq := hf _ i ((chart i).map_target hz)
    rw [(chart i).right_inv hz,coefficient] at eq
    exact (div_eq_iff (chartDensity_pos z).ne').mp eq |>.trans (mul_comm _ _)

end Levi.CP2.Bundle
