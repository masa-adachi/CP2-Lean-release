import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 5.1. Intrinsic compactly supported cutoffs

The topological sum represents a manifold by its disjoint open components.
On each component we use its intrinsic distance. Local compactness, completeness
and the length property imply properness by a metric Hopf–Rinow argument below.
On the sum, the cutoff is a locally finite construction with only finitely many
active components at each step. Its Lipschitz constant on every component is
at most 1/(n+1). The differential estimate is proved in local charts using
Rademacher's theorem and the directional speeds of coordinate lines.
-/

noncomputable section

namespace Levi.CompleteCutoff
open Filter Set Metric Topology MeasureTheory
open scoped NNReal

section HopfRinow

variable {M : Type*} [MetricSpace M]

/-- The approximate interpolation property of a length metric. -/
def Interpolates (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M, ∀ r s : ℝ, 0 ≤ r → 0 < s → dist y x < r + s →
    ∃ z ∈ closedBall x r, dist y z < s

/-- Curves with Lipschitz constants arbitrarily close to the distance
between their endpoints suffice. Only the two endpoint estimates are used. -/
theorem interpolates_of_paths
    (h : ∀ (x y : M) (b : ℝ), dist y x < b →
      ∃ (f : ℝ → M) (a : ℝ), a < b ∧ f 0 = x ∧ f 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, dist (f t) (f u) ≤ a * |t - u|) :
    Interpolates M := by
  intro x y r s hr hs hy
  obtain ⟨f,a,ha,h0,h1,hf⟩ := h x y _ hy
  let t := r / (r+s)
  have hb : 0 < r+s := by positivity
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr hb.le, (div_lt_one hb).mpr (lt_add_of_pos_right _ hs) |>.le⟩
  have ht' : t < 1 := (div_lt_one hb).mpr (lt_add_of_pos_right _ hs)
  have he : (r+s)*t = r := mul_div_cancel₀ _ hb.ne'
  refine ⟨f t, mem_closedBall.mpr ?_,?_⟩
  · have hd := hf t ht 0 (left_mem_Icc.mpr zero_le_one)
    rw [h0,sub_zero,abs_of_nonneg ht.1] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_right ha.le ht.1).trans_eq he)
  · have hd := hf 1 (right_mem_Icc.mpr zero_le_one) t ht
    rw [h1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd
    refine hd.trans_lt ((mul_lt_mul_of_pos_right ha (sub_pos.mpr ht')).trans_eq ?_)
    rw [mul_sub,mul_one,he]
    ring

/-- A complete locally compact length space is proper. If the reach of
compact closed balls were bounded, its supremum would give a totally
bounded closed ball, hence a compact ball admitting a compact thickening. -/
theorem proper_of_complete [CompleteSpace M] [LocallyCompactSpace M]
    (h : Interpolates M) : ProperSpace M := by
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro x R _hR
  by_contra hR
  let S : Set ℝ := {r | 0 ≤ r ∧ IsCompact (closedBall x r)}
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl,by rw [closedBall_zero]; exact isCompact_singleton⟩
  have hne : S.Nonempty := ⟨0,h0⟩
  have hb : BddAbove S := by
    refine ⟨R,fun r hr => le_of_not_ge fun ha => hR ?_⟩
    exact hr.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall ha)
  let m := sSup S
  have hm : 0 ≤ m := le_csSup hb h0
  have hc : IsCompact (closedBall x m) := by
    refine isCompact_of_totallyBounded_isClosed ?_ isClosed_closedBall
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup hne
      (show m - ε/2 < m from sub_lt_self m (half_pos hε))
    obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp hr.2.totallyBounded (ε/2) (half_pos hε)
    refine ⟨T,hT,?_⟩
    intro y hy
    obtain ⟨z,hz,hd⟩ := h x y r (ε/2) hr.1 (half_pos hε)
      ((mem_closedBall.mp hy).trans_lt (by linarith only [hr']))
    obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion₂.mpr ⟨w,hw,mem_ball.mpr ?_⟩
    exact (dist_triangle _ z _).trans_lt ((add_lt_add hd (mem_ball.mp hzw)).trans_eq (add_halves ε))
  obtain ⟨δ,hδ,hK⟩ := hc.exists_isCompact_cthickening
  have ht : m + δ/2 ∈ S := by
    refine ⟨by positivity,hK.of_isClosed_subset isClosed_closedBall ?_⟩
    intro y hy
    obtain ⟨z,hz,hd⟩ := h x y m δ hm hδ
      ((mem_closedBall.mp hy).trans_lt (add_lt_add_left (half_lt_self hδ) _))
    exact closedBall_subset_cthickening hz δ (mem_closedBall.mpr hd.le)
  exact not_lt_of_ge (le_csSup hb ht) (lt_add_of_pos_right m (half_pos hδ))

end HopfRinow

section Cutoffs
variable {M : Type*} [MetricSpace M]

/-- A radial profile with a plateau of radius R = n + 1. -/
def profile (n : ℕ) (o x : M) : ℝ :=
  min 1 (max 0 (2 - dist x o / (n + 1 : ℝ)))

theorem profile_range (n : ℕ) (o x : M) : profile n o x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem profile_one {n : ℕ} {o x : M} (h : dist x o ≤ (n+1:ℝ)) : profile n o x = 1 := by
  unfold profile
  apply min_eq_left
  exact le_max_of_le_right (by linarith [(div_le_one (by positivity : 0 < (n+1:ℝ))).mpr h])

theorem profile_zero {n : ℕ} {o x : M} (h : 2*(n+1:ℝ) ≤ dist x o) : profile n o x = 0 := by
  have he := (le_div_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr h
  unfold profile
  rw [max_eq_left (sub_nonpos.mpr he),min_eq_right zero_le_one]

theorem profile_lipschitz (n : ℕ) (o : M) :
    LipschitzWith (1 / (n+1 : ℝ≥0)) (profile n o) := by
  let f := fun x => 2 - dist x o / (n+1 : ℝ)
  have hf : LipschitzWith (1 / (n+1 : ℝ≥0)) f := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    simp only [f,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast]
    have h := div_le_div_of_nonneg_right (dist_triangle_left y o x)
      (by positivity : 0 ≤ (n+1 : ℝ))
    rw [add_div] at h
    linarith only [h,show 1/(n+1:ℝ)*dist x y = dist x y / (n+1:ℝ) by ring]
  exact (hf.const_max 0).const_min 1

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

/-- Only the first n+1 possible components need be active. -/
def cutoff (e : ι → ℕ) (o : ∀ i, X i) (n : ℕ) (x : Σ i, X i) : ℝ :=
  if e x.1 ≤ n then profile n (o x.1) x.2 else 0

theorem cutoff_lipschitz (e : ι → ℕ) (o : ∀ i, X i) (n : ℕ) (i : ι) :
    LipschitzWith (1/(n+1:ℝ≥0)) (cutoff e o n ∘ Sigma.mk i) := by
  by_cases h : e i ≤ n
  · simpa only [Function.comp_def,cutoff,h,if_true] using profile_lipschitz n (o i)
  · simp only [Function.comp_def,cutoff,h,if_false]
    exact (LipschitzWith.const (0:ℝ)).weaken (by positivity)

theorem cutoff_continuous (e : ι → ℕ) (o : ∀ i, X i) (n : ℕ) :
    Continuous (cutoff e o n) :=
  continuous_sigma_iff.mpr fun i => (cutoff_lipschitz e o n i).continuous

theorem cutoff_range (e : ι → ℕ) (o : ∀ i, X i) (n : ℕ) (x : Σ i, X i) :
    cutoff e o n x ∈ Icc (0:ℝ) 1 := by
  unfold cutoff
  split
  · exact profile_range _ _ _
  · exact left_mem_Icc.mpr zero_le_one

theorem cutoff_eventually (e : ι → ℕ) (o : ∀ i, X i) (x : Σ i, X i) :
    ∀ᶠ n in atTop, cutoff e o n x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (dist x.2 (o x.1))
  filter_upwards [eventually_ge_atTop (e x.1),eventually_ge_atTop N] with n hi hn
  rw [cutoff,if_pos hi]
  exact profile_one (by linarith [show (N:ℝ) ≤ n by exact_mod_cast hn])

theorem cutoff_compact [∀ i, ProperSpace (X i)] {e : ι → ℕ} (he : Function.Injective e)
    (o : ∀ i, X i) (n : ℕ) : HasCompactSupport (cutoff e o n) := by
  let K (i : ι) : Set (Σ j, X j) := Sigma.mk i '' closedBall (o i) (2*(n+1:ℝ))
  have hf : (e ⁻¹' Iic n).Finite := (finite_Iic n).preimage he.injOn
  have hc : IsCompact (⋃ i ∈ e ⁻¹' Iic n, K i) := hf.isCompact_biUnion fun i _ =>
    (isCompact_closedBall _ _).image continuous_sigmaMk
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  rintro ⟨i,x⟩ hx
  change (if e i ≤ n then profile n (o i) x else 0) ≠ 0 at hx
  split at hx
  · rename_i hi
    exact mem_iUnion₂.mpr ⟨i,hi,x,mem_closedBall.mpr (le_of_not_ge fun h => hx (profile_zero h)),rfl⟩
  · exact (hx rfl).elim

theorem exists_cutoffs [Countable ι] [∀ i, ProperSpace (X i)] (o : ∀ i, X i) :
    ∃ θ : ℕ → (Σ i, X i) → ℝ, (∀ n, HasCompactSupport (θ n)) ∧
      (∀ n x, θ n x ∈ Icc (0:ℝ) 1) ∧ (∀ x, Tendsto (fun n => θ n x) atTop (𝓝 1)) ∧
      (∀ (n : ℕ) i, LipschitzWith (1/(n+1:ℝ≥0)) (θ n ∘ Sigma.mk i)) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  exact ⟨cutoff e o,cutoff_compact he o,cutoff_range e o,fun x =>
    tendsto_const_nhds.congr' ((cutoff_eventually e o x).mono fun _ hx => hx.symm),cutoff_lipschitz e o⟩

end Cutoffs

section Manifold

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]

/-- Lemma 5.1 in the intrinsic metric, for an open decomposition of Y.
No enumeration of the components is needed as input. -/
theorem exists_on_complete [∀ i, CompleteSpace (X i)] [∀ i, LocallyCompactSpace (X i)]
    (p : (Σ i, X i) ≃ₜ Y) (o : ∀ i, X i) (h : ∀ i, Interpolates (X i)) :
    ∃ θ : ℕ → Y → ℝ, (∀ n, HasCompactSupport (θ n)) ∧
      (∀ n, Continuous (θ n)) ∧ (∀ n x, θ n x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, Tendsto (fun n => θ n x) atTop (𝓝 1)) ∧
      (∀ (n : ℕ) i, LipschitzWith (1/(n+1:ℝ≥0)) (θ n ∘ p ∘ Sigma.mk i)) := by
  let V (i : ι) : Set Y := p '' range (@Sigma.mk ι X i)
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨z,rfl⟩,he⟩
    exact hij (congrArg Sigma.fst (p.injective he.symm))
  have ho (i : ι) : IsOpen (V i) := p.isOpenMap _ isOpen_range_sigmaMk
  have hn (i : ι) : (V i).Nonempty :=
    ⟨p ⟨i,o i⟩,⟨i,o i⟩,⟨o i,rfl⟩,rfl⟩
  letI : Countable ι := hd.countable_of_isOpen_disjoint ho hn
  letI : ∀ i, ProperSpace (X i) := fun i => proper_of_complete (h i)
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  refine ⟨fun n => cutoff e o n ∘ p.symm,
    fun n => (cutoff_compact he o n).comp_homeomorph p.symm,
    fun n => (cutoff_continuous e o n).comp p.symm.continuous,
    fun n x => cutoff_range e o n (p.symm x),?_,?_⟩
  · intro x
    exact tendsto_const_nhds.congr' ((cutoff_eventually e o (p.symm x)).mono fun _ hx => hx.symm)
  · intro n i
    simpa only [Function.comp_def, p.symm_apply_apply] using cutoff_lipschitz e o n i

end Manifold

section Chart
open MeasureTheory.Measure

variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsAddHaarMeasure μ] {A : ℝ≥0} {U : Set E} {φ : E → M} {g : E → E → ℝ}

/-- In an inverse coordinate chart φ with metric speeds g(x,v), the
intrinsic Lipschitz estimate implies the dual-norm estimate almost everywhere.
The chart Lipschitz constant A is absent from that final bound. -/
theorem ae_chart_bound {θ : M → ℝ} {n : ℕ} (hθ : LipschitzWith (1/(n+1:ℝ≥0)) θ)
    (ho : IsOpen U) (hφ : LipschitzOnWith A φ U)
    (hs : ∀ x ∈ U, ∀ v, Tendsto
      (fun t : ℝ => |t|⁻¹ * dist (φ (x + t • v)) (φ x)) (𝓝[≠] 0) (𝓝 (g x v))) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ (θ ∘ φ) x ∧
      ∀ v, ‖fderiv ℝ (θ ∘ φ) x v‖ ≤ g x v / (n+1:ℝ) := by
  have hl := hθ.comp_lipschitzOnWith hφ
  filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxU
  have hd := (hx hxU).differentiableAt (ho.mem_nhds hxU)
  refine ⟨hd,fun v => ?_⟩
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt (θ ∘ φ) (fderiv ℝ (θ ∘ φ) x) (x + (0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hd.hasFDerivAt
  have hlim := (hf.comp_hasDerivAt 0 hp).tendsto_slope_zero.norm
  apply le_of_tendsto_of_tendsto hlim ((hs x hxU v).div_const (n+1:ℝ))
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,norm_smul,norm_inv,Real.norm_eq_abs]
  have hi := hθ.dist_le_mul (φ (x + t • v)) (φ x)
  simp only [dist_eq_norm (θ _),NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ |t|⁻¹)).trans_eq (by ring)

end Chart
end Levi.CompleteCutoff
