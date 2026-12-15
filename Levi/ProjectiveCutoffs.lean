import Levi.ProjectiveDistance

/-!
# Cutoffs on the complement in the projective plane

The Lipschitz constants are measured in the ambient projector distance.
The local bound is at each point, with a single sequence tending to zero.
The functions have compact support disjoint from the whole of K.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse Levi.Reference
open scoped NNReal

variable {I : Type*} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {Δ : Operator} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

theorem Presents.global_control {E : P → ℝ} (h : Presents F B) (hk : B.atlas.Witness K)
    (hn : ∀ y, 0 ≤ E y)
    (hl : ∀ x ∈ K, ∀ i, x ∈ (B.e i).source → ∃ a > 0,
      ∀ᶠ y in 𝓝[Kᶜ] x, a * boxDensity B K i y ^ 2 ≤ E y) :
    ∃ C > 0, ∀ y ∈ Kᶜ, punctureWeight K y ≤ C * Real.sqrt (1 + E y) := by
  classical
  let m := fun y => Real.sqrt (1 + E y)
  have hm (y : P) : 1 ≤ m y := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (hn y))
  have hb (x : P) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Kᶜ → punctureWeight K y ≤ c * m y := by
    by_cases hx : x ∈ K
    · obtain ⟨i,hi⟩ := hk.regular hx
      obtain ⟨L,hL,hb⟩ := h.puncture_control hk hx hi
      obtain ⟨a,ha,he⟩ := hl x hx i hi
      refine ⟨L / Real.sqrt a,eventually_inf_principal.mp ?_⟩
      filter_upwards [hb,he] with y hy hy'
      have hs := Real.sqrt_le_sqrt (hy'.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
      rw [Real.sqrt_mul ha.le,Real.sqrt_sq_eq_abs] at hs
      apply hy.trans
      rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr ha),mul_assoc,mul_comm _ (Real.sqrt a)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg a)).trans hs)
        (zero_le_one.trans hL)
    have hd := (hk.compact.isClosed.not_mem_iff_infDist_pos hk.nonempty).mp hx
    have hp : 0 < punctureWeight K x := inv_log_pos hd (dist_to_set_le_two hk.nonempty x)
    have hc : ContinuousAt (punctureWeight K) x := by
      have hd' := (continuous_infDist_pt K).continuousAt (x := x)
      have he : 0 < 8 / infDist x K := div_pos (by norm_num) hd
      exact continuousAt_const.div (hd'.mul
        ((continuousAt_const.div hd' hd.ne').log he.ne')) (one_div_pos.mp hp).ne'
    refine ⟨punctureWeight K x + 1,?_⟩
    filter_upwards [hc.eventually (ge_mem_nhds (lt_add_one _))] with y hy _
    exact le_trans hy (le_mul_of_one_le_right (by positivity) (hm y))
  choose a ha using hb
  choose U hU ho hx using fun x => _root_.eventually_nhds_iff.mp (ha x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨c,hc⟩ := (s.finite_toSet.image a).bddAbove
  refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro y hy
  obtain ⟨x,hxs,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact (hU x y hxy hy).trans (mul_le_mul_of_nonneg_right
    ((hc (mem_image_of_mem _ hxs)).trans (le_max_right _ _)) (Real.sqrt_nonneg _))

structure MetricCutoffs (K : Set P) (m : P → ℝ) where
  cut : ℕ → P → ℝ
  lip : ∀ n, LocallyLipschitz (cut n)
  support : ∀ n, tsupport (cut n) ⊆ Kᶜ
  compact : ∀ n, HasCompactSupport (cut n)
  range : ∀ n x, cut n x ∈ Icc (0:ℝ) 1
  limit : ∀ x ∈ Kᶜ, Tendsto (fun n => cut n x) atTop (𝓝 1)
  t : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ t n
  small : Tendsto t atTop (𝓝 0)
  control : ∀ n x, x ∈ Kᶜ → ∃ L : ℝ≥0, (L:ℝ) ≤ t n * m x ∧
    ∃ U ∈ 𝓝 x, LipschitzOnWith L (cut n) U

theorem metric_cutoffs {m : P → ℝ} (hc : IsClosed K) (hn : K.Nonempty)
    {C : ℝ} (hp : 0 < C) (hl : ∀ y ∈ Kᶜ, punctureWeight K y ≤ C * m y) :
    Nonempty (MetricCutoffs K m) := by
  refine ⟨⟨distanceCut K,distanceCut_lip hc hn (dist_to_set_le_two hn),distanceCut_support K,
    fun n => (isClosed_tsupport _).isCompact,fun n x => distanceCut_range (dist_to_set_le_two hn x) n,
    fun _ hx => distanceCut_limit hc hn hx,fun n => 2 * stepSize n * C,
    fun n => (mul_pos (mul_pos (by norm_num) (stepSize_pos n)) hp).le,?_,?_⟩⟩
  · simpa using (stepSize_zero.const_mul 2).mul_const C
  intro n x hx
  obtain ⟨L,hL,h⟩ := distanceCut_control hc hn hx (dist_to_set_le_two hn x) n
  refine ⟨L,hL.trans ?_,h⟩
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (hl x hx) (mul_pos (by norm_num) (stepSize_pos n)).le

theorem Background.metric_cutoffs (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    Nonempty (MetricCutoffs K (fun x => Real.sqrt (1 + D.E (D.offset K j χ) x))) := by
  obtain ⟨_,hp,hc⟩ := h.global_control (E := D.E (D.offset K j χ)) hk
    (fun y => mul_nonneg (D.nonneg y) (Real.exp_pos _).le)
    (fun _ hx i hi => ⟨_,half_pos (D.pos i _ hi),
      lower_of_density_limit (D.pos i _ hi) hk hx hi (D.length_ratio hk A hx hi)⟩)
  exact Levi.CP2.metric_cutoffs hk.compact.isClosed hk.nonempty hp hc

end Levi.CP2
