import Levi.Complement
import Mathlib.Analysis.PSeries

/-!
# Capacity of disjoint transitions

Keep a single local metric and frame. The supports of the cutoffs are
nested, and the next cutoff is one throughout the preceding transition.
Test with the square of a finite weighted sum of cutoffs. Mixed terms
reduce to the smaller cutoff. Consequently only the single and square
tests need coordinate partitions. The flux at each point comes from at
most one transition, and the final estimate has squared weights.

The residual is controlled only up to the largest cutoff used. In
particular, no global integral of the lift or its derivatives is needed.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open Levi.Forms Levi.Applications Levi.Integration Levi.Reference
open Levi.CP2

namespace Levi.Complement

variable {K : Set P} {m : ℝ} {R W : Type*}
    [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

/-- Common metric and reference, with single and squared Stokes partitions.
The transition condition is stated using the evaluated differential.
For a finite family take depth = {0,...,N} and repeat the last test
beyond N. For an exhaustion take depth = univ. -/
structure Nested (K : Set P) (m : ℝ) (R W : Type*)
    [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  ref : P → ℝ
  vanish : ∀ x ∈ K, ref x = 0
  reference : LocalStokes.Partition fs (fun x => ref x - 2 * m ^ 2)
  jet : Domain K → Jet
  frame : ∀ y, Frame R W (jet y)
  agree : ∀ y, (frame y).ref = ref y.val
  θ : ℕ → Domain K → ℝ
  range : ∀ n y, θ n y ∈ Icc (0 : ℝ) 1
  cut : ∀ n y, (frame y).Cut (θ n y)
  depth : Set ℕ
  nested : ∀ i j, i < j → j ∈ depth → ∀ y,
    (θ i y = 0 ∧ (frame y).ev ((frame y).D.d (cut i y).χ) = 0) ∨
    (θ j y = 1 ∧ (frame y).ev ((frame y).D.d (cut j y).χ) = 0)
  single : ∀ n, LocalStokes.Partition (vol K) (fun y => (cut n y).exactCoeff)
  square : ∀ n, LocalStokes.Partition (vol K) (fun y => (Flux.square (cut n y)).exactCoeff)
  A : ℕ → Domain K → ℝ
  t : ℕ → ℝ
  t_nonneg : ∀ n, 0 ≤ t n
  shell : ∀ n y, Flux.Shell (cut n y) (t n) (A n y)
  intA : ∀ n, Integrable (fun y => A n y ^ 2) (vol K)
  intError : ∀ n, Integrable (fun y => (θ n y * (jet y).residual) ^ 2) (vol K)

namespace Nested

variable (S : Nested K m R W)

/-- The required nesting holds through level n. -/
def Through (n : ℕ) : Prop := ∀ i ≤ n, i ∈ S.depth

def test (n : ℕ) : Test K m R W where
  ref := S.ref
  vanish := S.vanish
  reference := S.reference
  jet := S.jet
  frame := S.frame
  agree := S.agree
  θ := S.θ n
  nonneg y := (S.range n y).1
  cut := S.cut n
  primitive := S.square n
  A := S.A n
  t := S.t n
  t_nonneg := S.t_nonneg n
  shell := S.shell n
  intA := S.intA n
  intError := S.intError n

private theorem plateau {j : Jet} {L : Frame R W j} {r : ℝ} {C : L.Cut r}
    (hd : L.ev (L.D.d C.χ) = 0) : C.flux = 0 := by
  rw [Frame.Cut.flux, Frame.coeff, map_mul, hd, zero_mul, map_zero, Complex.zero_re]

private theorem separated {i j : ℕ} (h : i < j) (hj : j ∈ S.depth) (y : Domain K) :
    (S.θ i y = 0 ∧ (S.cut i y).flux = 0) ∨
    (S.θ j y = 1 ∧ (S.cut j y).flux = 0) := by
  rcases S.nested i j h hj y with ⟨he,hd⟩ | ⟨he,hd⟩
  · exact .inl ⟨he,plateau hd⟩
  · exact .inr ⟨he,plateau hd⟩

/-- The exact coefficient for the product of two cutoffs. -/
def pair (i j : ℕ) (y : Domain K) : ℝ :=
  S.θ i y * S.θ j y * ((S.jet y).density - (S.frame y).ref)
    + S.θ i y * (S.cut j y).flux + S.θ j y * (S.cut i y).flux

theorem pair_off_diag {i j : ℕ} (h : i < j) (hj : j ∈ S.depth) (y : Domain K) :
    S.pair i j y = (S.cut i y).exactCoeff := by
  have he := (S.cut i y).identity
  unfold pair
  rcases S.separated h hj y with ⟨hx,hf⟩ | ⟨hx,hf⟩
  · simp only [hf,hx] at he ⊢
    linarith only [he]
  · simp only [hf,hx]
    linarith only [he]

theorem pair_diag (i : ℕ) (y : Domain K) :
    S.pair i i y = (Flux.square (S.cut i y)).exactCoeff := by
  have he := (Flux.square (S.cut i y)).identity
  rw [Flux.square_flux] at he
  unfold pair
  linarith only [he]

theorem pair_exact (i j : ℕ) (hi : i ∈ S.depth) (hj : j ∈ S.depth) : ExactIntegral (vol K) (S.pair i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show S.pair i j = _ from funext (S.pair_off_diag h hj)]
    exact (S.single i).exactIntegral
  · rw [show S.pair i i = _ from funext (S.pair_diag i)]
    exact (S.square i).exactIntegral
  · have he : S.pair i j = S.pair j i := by funext; unfold pair; ring
    rw [he,show S.pair j i = _ from funext (S.pair_off_diag h hi)]
    exact (S.single j).exactIntegral

/-- The product expansion keeps the mixed terms before integration. -/
def quadratic (s : Finset ℕ) (w : ℕ → ℝ) (y : Domain K) :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * S.pair i j y

theorem quadratic_exact (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ S.depth) (w : ℕ → ℝ) :
    ExactIntegral (vol K) (S.quadratic s w) := by
  have hi (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :=
    (S.pair_exact i j (hs i hi) (hs j hj)).integrable.const_mul (w i * w j)
  have hj (i : ℕ) (h : i ∈ s) := integrable_finset_sum s (hi i h)
  refine ⟨integrable_finset_sum s hj,?_⟩
  unfold quadratic
  rw [integral_finset_sum s hj]
  apply Finset.sum_eq_zero
  intro i h1
  rw [integral_finset_sum s (hi i h1)]
  apply Finset.sum_eq_zero
  intro j h2
  rw [integral_const_mul,(S.pair_exact i j (hs i h1) (hs j h2)).zero,mul_zero]

theorem expand (s : Finset ℕ) (w : ℕ → ℝ) (y : Domain K) :
    S.quadratic s w y =
      (∑ i ∈ s, w i * S.θ i y) ^ 2 * ((S.jet y).density - (S.frame y).ref) +
      2 * (∑ i ∈ s, w i * S.θ i y) * (∑ i ∈ s, w i * (S.cut i y).flux) := by
  unfold quadratic
  have htwo (a b : ℝ) : 2 * a * b = a * b + b * a := by ring
  rw [pow_two,htwo]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold pair
  ring

/-- At a transition the entire accumulated cutoff value contributes to
absorption. Only the weight of this transition multiplies its flux. -/
private theorem absorb (y : Domain K) (i : ℕ) (h : (S.cut i y).flux ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * a * (b * (S.cut i y).flux) ≤
      a ^ 2 * ((S.jet y).H.energy + (S.jet y).torsion) +
      5 * (b ^ 2 * (S.t i ^ 2 * S.A i y ^ 2)) := by
  rcases S.shell i y with ⟨_,hd⟩ | ⟨L,hd | ⟨hm,⟨B⟩⟩⟩
  · exact (h (plateau hd)).elim
  · exact (h (plateau hd)).elim
  have hflux := mul_le_mul_of_nonneg_left (Flux.Lift.flux_refined B (S.t_nonneg i))
    (show 0 ≤ 2 * a * b by positivity)
  have hH := sq_nonneg (a * Real.sqrt (S.jet y).H.energy - 2 * b * S.t i * S.A i y)
  rw [sub_sq, mul_pow a, Real.sq_sqrt (Flux.energy_nonneg _)] at hH
  have hZ := sq_nonneg (a * ‖L.z‖ - b * S.t i * S.A i y)
  have ht := mul_le_mul_of_nonneg_left (L.mass hm) (sq_nonneg a)
  linarith only [hflux,hH,hZ,ht]

private theorem weighted_flux (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ S.depth)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (y : Domain K) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (∑ i ∈ s, w i * (S.cut i y).flux) ≤
      a ^ 2 * ((S.jet y).H.energy + (S.jet y).torsion) +
      5 * ∑ i ∈ s, w i ^ 2 * (S.t i ^ 2 * S.A i y ^ 2) := by
  have hn (i : ℕ) (_ : i ∈ s) : 0 ≤ w i ^ 2 * (S.t i ^ 2 * S.A i y ^ 2) := by positivity
  by_cases he : ∃ i ∈ s, (S.cut i y).flux ≠ 0
  · obtain ⟨i,hi,hf⟩ := he
    have hzero (j : ℕ) (hj : j ∈ s) (hne : j ≠ i) : w j * (S.cut j y).flux = 0 := by
      apply mul_eq_zero_of_right
      rcases lt_or_gt_of_ne hne with h | h
      · exact ((S.separated h (hs i hi) y).resolve_right (fun h => hf h.2)).2
      · exact ((S.separated h (hs j hj) y).resolve_left (fun h => hf h.2)).2
    rw [Finset.sum_eq_single_of_mem i hi hzero]
    exact (S.absorb y i hf ha (hw i)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum hn hi) (by norm_num)))
  · push_neg at he
    have hz : (∑ i ∈ s, w i * (S.cut i y).flux) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i hi,mul_zero]
    rw [hz,mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg a)
      (add_nonneg (Flux.energy_nonneg _) (S.jet y).torsion_nonneg))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg hn))

private theorem ref_weight (s : Finset ℕ) (w : ℕ → ℝ) (y : Domain K) :
    (∑ i ∈ s, w i * S.θ i y) ^ 2 * (S.frame y).ref =
    (∑ i ∈ s, w i) ^ 2 * (S.frame y).ref := by
  by_cases hr : (S.frame y).ref = 0
  · simp [hr]
  have he (i : ℕ) : S.θ i y = 1 := by
    rcases S.shell i y with ⟨h,_⟩ | ⟨A,_⟩
    · exact h
    · exact (hr A.ref_zero).elim
  simp only [he,mul_one]

private theorem monotone (y : Domain K) {i j : ℕ} (hij : i ≤ j) (hj : j ∈ S.depth) :
    S.θ i y ≤ S.θ j y := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  rcases S.separated h hj y with ⟨he,_⟩ | ⟨he,_⟩
  · exact le_trans (le_of_eq he) (S.range j y).1
  · exact le_trans (S.range i y).2 (le_of_eq he.symm)

/-- A finite weighted test, compared to the residual inside the last cutoff. -/
theorem pointwise (n : ℕ) (hn : S.Through n) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (y : Domain K) :
    (∑ i ∈ Finset.range n, w i) ^ 2 * (S.frame y).ref +
      S.quadratic (Finset.range n) w y ≤
    (∑ i ∈ Finset.range n, w i) ^ 2 * (S.θ n y * (S.jet y).residual) ^ 2 +
      5 * ∑ i ∈ Finset.range n, w i ^ 2 * (S.t i ^ 2 * S.A i y ^ 2) := by
  let s := Finset.range n
  have ha : 0 ≤ ∑ i ∈ s, w i * S.θ i y :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (S.range i y).1
  have hle : ∑ i ∈ s, w i * S.θ i y ≤ (∑ i ∈ s, w i) * S.θ n y := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (S.monotone y (Finset.mem_range.mp hi).le (hn n le_rfl)) (hw i)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hle 2)
    (sq_nonneg (S.jet y).residual)
  rw [S.expand, Flux.density_energy]
  linarith only [hh, S.weighted_flux s (fun _ h => hn _ (Finset.mem_range.mp h).le) w hw y ha, S.ref_weight s w y]

/-- Integrate the square of the combined cutoff. All cross terms
disappear by the single-cutoff Stokes identities. -/
theorem weighted_bound (hK : IsCompact K) (hm : m ≠ 0) (n : ℕ) (hn : S.Through n)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ Finset.range n, w i) ^ 2 *
      (2 * m ^ 2 * (∫ x, rho x) - (S.test n).error) ≤
      5 * ∑ i ∈ Finset.range n, w i ^ 2 * (S.test i).cost := by
  have hs := hK.isClosed.measurableSet
  have hc := mul_pos zero_lt_two (sq_pos_of_ne_zero hm)
  have G := canonical hc S.vanish S.reference.decomposition
  have ir : Integrable (fun y => (S.frame y).ref) (vol K) := by
    simp_rw [S.agree]
    exact G.integrable_outside hs
  have norm : (∫ y, (S.frame y).ref ∂vol K) = 2 * m ^ 2 * (∫ x, rho x) := by
    simp_rw [S.agree]
    exact (FS.modified_integral hm hs S.vanish S.reference.decomposition).trans
      (FS.square_integral m)
  let s := Finset.range n
  let a := (∑ i ∈ s, w i) ^ 2
  have ht := S.quadratic_exact s (fun _ h => hn _ (Finset.mem_range.mp h).le) w
  have ia (i : ℕ) (_ : i ∈ s) :=
    ((S.intA i).const_mul (S.t i ^ 2)).const_mul (w i ^ 2)
  have ib := integrable_finset_sum s ia
  have he := (S.intError n).const_mul a
  have hh := integral_mono ((ir.const_mul a).add ht.integrable)
    (he.add (ib.const_mul 5)) (S.pointwise n hn w hw)
  simp only [Pi.add_apply] at hh
  rw [integral_add (ir.const_mul a) ht.integrable, ht.zero, add_zero, integral_const_mul,
      norm, integral_add he (ib.const_mul 5), integral_const_mul, integral_const_mul,
      integral_finset_sum s ia] at hh
  simp only [integral_const_mul] at hh
  rw [mul_sub, sub_le_iff_le_add']
  exact hh

/-- Optimized form. Each nonnegative weight may be as large as the
reciprocal of the scaled shell energy. Normalization is unnecessary. -/
theorem capacity (hK : IsCompact K) (hm : m ≠ 0) (n : ℕ) (hn : S.Through n)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i < n, w i * (S.test i).cost ≤ 1) :
    (∑ i ∈ Finset.range n, w i) *
      (2 * m ^ 2 * (∫ x, rho x) - (S.test n).error) ≤ 5 := by
  have hh := S.weighted_bound hK hm n hn w hw
  have he : (∑ i ∈ Finset.range n, w i ^ 2 * (S.test i).cost) ≤
      ∑ i ∈ Finset.range n, w i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_two, mul_assoc]
    exact mul_le_of_le_one_right (hw i) (ht i (Finset.mem_range.mp hi))
  have h0 : 0 ≤ ∑ i ∈ Finset.range n, w i := Finset.sum_nonneg fun i _ => hw i
  rcases h0.eq_or_lt with h | h
  · rw [← h,zero_mul]; norm_num
  apply le_of_mul_le_mul_left _ h
  rw [← mul_assoc, ← pow_two, mul_comm _ (5 : ℝ)]
  exact hh.trans (mul_le_mul_of_nonneg_left he (by norm_num))

/-- No single-cutoff cost limit is required. A uniform gap below the
reference mass implies that the reciprocals of the costs are summable. -/
theorem summable_of_gap (hK : IsCompact K) (hm : m ≠ 0)
    (full : ∀ i, i ∈ S.depth) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ n, (S.test n).error + δ ≤ 2 * m ^ 2 * (∫ x, rho x))
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, w i * (S.test i).cost ≤ 1) :
    Summable w ∧ (∑' i, w i) ≤ 5 / δ := by
  have he (n : ℕ) : (∑ i ∈ Finset.range n, w i) ≤ 5 / δ := by
    rw [le_div_iff₀ hδ]
    exact le_trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (gap n))
      (Finset.sum_nonneg fun i _ => hw i)) (S.capacity hK hm n (fun i _ => full i) w hw fun i _ => ht i)
  exact ⟨summable_of_sum_range_le hw he,Real.tsum_le_of_sum_range_le hw he⟩

theorem reciprocal_bound (hK : IsCompact K) (hm : m ≠ 0)
    (full : ∀ i, i ∈ S.depth) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ n, (S.test n).error + δ ≤ 2 * m ^ 2 * (∫ x, rho x)) :
    Summable (fun i => (S.test i).cost⁻¹) ∧
      (∑' i, (S.test i).cost⁻¹) ≤ 5 / δ := by
  have hp (i : ℕ) : 0 < (S.test i).cost := by
    linarith only [hδ,gap i,(S.test i).lower_bound hK hm]
  exact S.summable_of_gap hK hm full hδ gap _ (fun i => (inv_pos.mpr (hp i)).le)
    (fun i => (inv_mul_cancel₀ (hp i).ne').le)

/-- Uniform linear growth of the costs up to a finite depth gives a
harmonic improvement over the estimate for just one cutoff. -/
theorem harmonic_bound (hK : IsCompact K) (hm : m ≠ 0) (n : ℕ) (hn : S.Through n)
    {B : ℝ} (hB : 0 < B) (hc : ∀ i < n, (S.test i).cost ≤ B * (i + 1 : ℝ)) :
    (∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ)) *
      (2 * m ^ 2 * (∫ x, rho x) - (S.test n).error) ≤ 5 * B := by
  let w := fun i : ℕ => (1 / (i + 1) : ℝ) / B
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have ht (i : ℕ) (hi : i < n) : w i * (S.test i).cost ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hc i hi) (hw i)).trans ?_
    unfold w
    rw [← mul_assoc,div_mul_cancel₀ _ hB.ne',div_mul_cancel₀ _ (by positivity)]
  have h := S.capacity hK hm n hn w hw ht
  unfold w at h
  rw [← Finset.sum_div,div_mul_eq_mul_div,div_le_iff₀ hB] at h
  exact h

/-- For positive costs, summability of the reciprocal forces the
cumulative cost to grow strictly faster than quadratically. -/
private theorem growth {c : ℕ → ℝ} (hc : ∀ i, 0 < c i)
    (hs : Summable (fun i => (c i)⁻¹)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, c i) / (n : ℝ)^2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let B := |b| + 1
  have hB : 0 < B := by unfold B; positivity
  have he : (4 * B)⁻¹ > 0 := by positivity
  have hl := hs.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := (hl.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  filter_upwards [eventually_ge_atTop (2*N + 1)] with n hn
  have hnn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : N ≤ n := by omega
  have htail : (∑ i ∈ Finset.Ico N n, (c i)⁻¹) ≤ (4 * B)⁻¹ := by
    rw [Finset.sum_Ico_eq_sub _ hsub]
    have hb := hs.sum_le_tsum (Finset.range n) (fun i _ => (inv_pos.mpr (hc i)).le)
    linarith only [hb,hN]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.Ico N n)
    (r := fun _ => (1 : ℝ)) (f := c) (g := fun i => (c i)⁻¹)
    (fun i _ => (hc i).le) (fun i _ => (inv_pos.mpr (hc i)).le)
    (fun i _ => by simp only [one_pow,mul_inv_cancel₀ (hc i).ne'])
  simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hsub] at hcs
  have hsmall : (∑ i ∈ Finset.Ico N n, c i) ≤ ∑ i ∈ Finset.range n, c i := by
    rw [Finset.sum_Ico_eq_sub _ hsub]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => (hc i).le)
  have hbig := hcs.trans (mul_le_mul hsmall htail
    (Finset.sum_nonneg fun i _ => (inv_pos.mpr (hc i)).le)
    (Finset.sum_nonneg fun i _ => (hc i).le))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 4 * B)] at hbig
  have half : 2 * (N : ℝ) ≤ n := by exact_mod_cast (show 2 * N ≤ n by omega)
  have vs : (n : ℝ) ^ 2 ≤ (2 * ((n : ℝ) - N)) ^ 2 :=
    pow_le_pow_left₀ hnn.le (by linarith only [half]) _
  have hb : b ≤ B := (le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)
  refine hb.trans ((le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left vs hB.le,hbig]

theorem superquadratic (hK : IsCompact K) (hm : m ≠ 0)
    (full : ∀ i, i ∈ S.depth) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ n, (S.test n).error + δ ≤ 2 * m ^ 2 * (∫ x, rho x)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (S.test i).cost) / (n : ℝ)^2)
      atTop atTop := by
  refine growth (fun i => ?_) (S.reciprocal_bound hK hm full hδ gap).1
  linarith only [hδ,gap i,(S.test i).lower_bound hK hm]

section Varying

variable (T : ℕ → Nested K m R W)

/-- The metric, the frames and all the partitions may vary from one
finite family to the next. Even the weights can be chosen after seeing
the costs. No single family is required to provide an infinite exhaustion. -/
theorem residual_floor (hK : IsCompact K) (hm : m ≠ 0)
    (depth : ∀ n, (T n).Through n) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n i, 0 ≤ w n i)
    (ht : ∀ n i, i < n → w n i * ((T n).test i).cost ≤ 1)
    (large : Tendsto (fun n => ∑ i ∈ Finset.range n, w n i) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 2 * m ^ 2 * (∫ x, rho x) - ε ≤ ((T n).test n).error := by
  filter_upwards [(large.atTop_mul_const hε).eventually (eventually_gt_atTop 5)] with n hn
  have h := (T n).capacity hK hm n (depth n) (w n) (hw n) (ht n)
  by_contra! he
  have hp := mul_le_mul_of_nonneg_left (show ε ≤
      2 * m ^ 2 * (∫ x, rho x) - ((T n).test n).error by linarith only [he])
      (Finset.sum_nonneg (s := Finset.range n) (fun i _ => hw n i))
  exact (not_lt.mpr (hp.trans h)) hn

/-- Even if scaled shell energies grow linearly with transition number,
the residual must asymptotically recover the full reference mass. -/
theorem residual_floor_linear (hK : IsCompact K) (hm : m ≠ 0)
    (depth : ∀ n, (T n).Through n) {B : ℝ} (hB : 0 < B)
    (hc : ∀ n i, i < n → ((T n).test i).cost ≤ B * (i + 1 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 2 * m ^ 2 * (∫ x, rho x) - ε ≤ ((T n).test n).error := by
  have hh := Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const hε
  filter_upwards [hh.eventually (eventually_gt_atTop (5 * B))] with n hn
  have h := (T n).harmonic_bound hK hm n (depth n) hB (hc n)
  by_contra! he
  have hp := mul_le_mul_of_nonneg_left (show ε ≤
      2 * m ^ 2 * (∫ x, rho x) - ((T n).test n).error by linarith only [he])
      (show 0 ≤ ∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ) by positivity)
  exact (not_lt.mpr (hp.trans h)) hn

/-- Apply the collar estimates to the outer cutoff of each test. The
inner transitions only need a linear bound for their individual costs.
There is no condition on the cost of the outer cutoff. -/
theorem impossible_of_strips_linear {s : ℕ → ℝ} {C B : ℝ}
    (hK : IsCompact K) (hm : m ≠ 0) (hC : 0 ≤ C) (hs : Tendsto s atTop (𝓝 0))
    (strips : ∀ n, Barrier.Cutoff (vol K) (s n) C (fun y => ((T n).jet y).residual))
    (depth : ∀ n, (T n).Through n) (hB : 0 < B)
    (hc : ∀ n i, i < n → ((T n).test i).cost ≤ B * (i + 1 : ℝ)) : False := by
  have herr := error_of_strips (fun n => (T n).test n) hC hs
    (fun n y => ((T n).range n y).2) strips
  have hpos := mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) mass_positive
  have h := ge_of_tendsto herr
    (residual_floor_linear T hK hm depth hB hc (half_pos hpos))
  linarith only [h,hpos]

end Varying
end Nested
end Levi.Complement
