import Levi.FS
import Levi.Flux

/-!
# A quantitative obstruction on the complement of a compact subset of ℂP²

Two coordinate partitions are used. On the whole plane the first is for
the transgression from the logarithmic reference curvature to the modified
one. On the complement the second is for the cutoff of the combined
primitive. The two applications of Stokes are proved by chart integration.

The data in a test are geometric and analytic inputs. In particular this
file does not construct a test from a foliation or a hypersurface.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open Levi.Forms Levi.Applications Levi.Integration Levi.Reference
open Levi.CP2

namespace Levi.Complement

abbrev Domain (K : Set P) := ↥(Kᶜ : Set P)
abbrev vol (K : Set P) : Measure (Domain K) := outside fs K

variable {K : Set P} {m : ℝ} {R W : Type*}
    [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

/-- A single test for a curvature potential m log(1+|z|²+|w|²) in the
(i/2)∂∂̄ convention. The reference `ref` is global. All other metric
data are confined to the complement. Sign, integrability and normalization
of the global reference integral will follow from the first partition. -/
structure Test (K : Set P) (m : ℝ) (R W : Type*)
    [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  ref : P → ℝ
  vanish : ∀ x ∈ K, ref x = 0
  reference : LocalStokes.Partition fs (fun x => ref x - 2 * m ^ 2)
  jet : Domain K → Jet
  frame : ∀ y, Frame R W (jet y)
  agree : ∀ y, (frame y).ref = ref y.val
  θ : Domain K → ℝ
  nonneg : ∀ y, 0 ≤ θ y
  cut : ∀ y, (frame y).Cut (θ y)
  primitive : LocalStokes.Partition (vol K) (fun y => (Flux.square (cut y)).exactCoeff)
  A : Domain K → ℝ
  t : ℝ
  t_nonneg : 0 ≤ t
  shell : ∀ y, Flux.Shell (cut y) t (A y)
  intA : Integrable (fun y => A y ^ 2) (vol K)
  intError : Integrable (fun y => (θ y * (jet y).residual) ^ 2) (vol K)

namespace Test

variable (T : Test K m R W)

def error : ℝ := ∫ y, (T.θ y * (T.jet y).residual) ^ 2 ∂vol K
def energy : ℝ := ∫ y, T.A y ^ 2 ∂vol K
def cost : ℝ := T.t ^ 2 * T.energy

theorem reference_positive (hK : IsCompact K) (hm : m ≠ 0) :
    0 < ∫ y, (T.frame y).ref ∂vol K := by
  simp_rw [T.agree]
  exact FS.modified_positive hm hK.isClosed.measurableSet T.vanish T.reference.decomposition

/-- No integral of an exact form or Chern number occurs among the inputs.
The compact-core and shell cases of the pointwise inequality are integrated
together. This avoids separate integrability of the curvature and flux. -/
theorem lower_bound (hK : IsCompact K) (hm : m ≠ 0) :
    2 * m ^ 2 * (∫ x, rho x) ≤ T.error + 5 * T.cost := by
  have hs := hK.isClosed.measurableSet
  have hc := mul_pos zero_lt_two (sq_pos_of_ne_zero hm)
  have G := canonical hc T.vanish T.reference.decomposition
  have ir : Integrable (fun y => (T.frame y).ref) (vol K) := by
    simp_rw [T.agree]
    exact G.integrable_outside hs
  have norm : (∫ y, (T.frame y).ref ∂vol K) = 2 * m ^ 2 * (∫ x, rho x) := by
    simp_rw [T.agree]
    exact (FS.modified_integral hm hs T.vanish T.reference.decomposition).trans
      (FS.square_integral m)
  have exactCut := T.primitive.exactIntegral
  have h := integral_mono (ir.add exactCut.integrable)
    (T.intError.add (T.intA.const_mul (5 * T.t ^ 2)))
    (fun y => Flux.shell_pointwise (T.shell y) T.t_nonneg (T.nonneg y))
  simp only [Pi.add_apply] at h
  rw [integral_add ir exactCut.integrable, exactCut.zero, add_zero, norm,
    integral_add T.intError (T.intA.const_mul _), integral_const_mul, mul_assoc 5] at h
  exact h

theorem bound_exact (hK : IsCompact K) (hm : m ≠ 0)
    (h : ∀ y, (T.jet y).residual = 0) :
    2 * m ^ 2 * (∫ x, rho x) ≤ 5 * T.t ^ 2 * T.energy := by
  have he : T.error = 0 := by simp [error, h]
  rw [mul_assoc 5]
  simpa only [he, zero_add, cost] using T.lower_bound hK hm

end Test

/-- Allow all geometric data, including the metric and the partitions,
to vary with the test. Both limits concern nonnegative errors. -/
structure Approximation (K : Set P) (m : ℝ) (R W : Type*)
    [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  test : ℕ → Test K m R W
  error_limit : Tendsto (fun n => (test n).error) atTop (𝓝 0)
  cost_limit : Tendsto (fun n => (test n).cost) atTop (𝓝 0)

/-- A fixed positive reference mass rules out simultaneous smallness of
the trace residual and the scaled energy on the moving shell. -/
theorem Approximation.impossible (D : Approximation K m R W)
    (hK : IsCompact K) (hm : m ≠ 0) : False := by
  have h := ge_of_tendsto (D.error_limit.add (D.cost_limit.const_mul 5))
    (Eventually.of_forall fun n => (D.test n).lower_bound hK hm)
  rw [mul_zero, zero_add] at h
  exact not_lt.mpr h (mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) mass_positive)

/-- If the trace residual and the cutoff rate tend to zero, the unscaled
energy must diverge. There is no need to assume a limit for that energy. -/
theorem energy_diverges (T : ℕ → Test K m R W) (hK : IsCompact K) (hm : m ≠ 0)
    (err : Tendsto (fun n => (T n).error) atTop (𝓝 0))
    (rate : Tendsto (fun n => (T n).t) atTop (𝓝 0)) :
    Tendsto (fun n => (T n).energy) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have lim := err.add (((rate.pow 2).mul_const b).const_mul 5)
  have pos : 0 + 5 * ((0 : ℝ) ^ 2 * b) < 2 * m ^ 2 * (∫ x, rho x) := by
    simpa using mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) mass_positive
  filter_upwards [lim.eventually (gt_mem_nhds pos)] with n hn
  by_contra! h
  apply (not_lt.mpr ((T n).lower_bound hK hm))
  exact lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le (sq_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 5)) _) hn


section Collar

variable (T : ℕ → Test K m R W)

/-- A full residual estimate on two collar strips gives convergence of
the error after multiplication by the auxiliary shell cutoff. -/
theorem error_of_strips {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : Tendsto s atTop (𝓝 0)) (hθ : ∀ n y, (T n).θ y ≤ 1)
    (strips : ∀ n, Barrier.Cutoff (vol K) (s n) C
      (fun y => ((T n).jet y).residual)) :
    Tendsto (fun n => (T n).error) atTop (𝓝 0) := by
  have bound := Barrier.tendsto_energy (vol K) hC hs strips
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
  · intro n
    exact integral_nonneg fun _ => sq_nonneg _
  intro n
  apply integral_mono (T n).intError (Barrier.energy_estimate (vol K) (strips n)).1
  intro y
  dsimp only
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ((T n).nonneg y) (hθ n y))

/-- A truncated lift estimate. The unweighted envelope r²B need not be
integrable. The shell is truncated at t r ≤ 2, so its scaled density is
dominated by 4B and converges pointwise to zero. -/
theorem cost_of_truncation {r B : Domain K → ℝ}
    (rate : Tendsto (fun n => (T n).t) atTop (𝓝 0))
    (hr : 0 ≤ r) (hb : 0 ≤ B) (hi : Integrable B (vol K))
    (size : ∀ n y, (T n).A y ^ 2 ≤ r y ^ 2 * B y)
    (trunc : ∀ n y, (T n).A y ≠ 0 → (T n).t * r y ≤ 2) :
    Tendsto (fun n => (T n).cost) atTop (𝓝 0) := by
  let f : ℕ → Domain K → ℝ := fun n y => (T n).t ^ 2 * (T n).A y ^ 2
  have lower (n : ℕ) (y : Domain K) : 0 ≤ f n y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have upper (n : ℕ) (y : Domain K) :
      f n y ≤ (T n).t ^ 2 * (r y ^ 2 * B y) :=
    mul_le_mul_of_nonneg_left (size n y) (sq_nonneg _)
  have dom (n : ℕ) : ∀ᵐ y ∂vol K, ‖f n y‖ ≤ 4 * B y := by
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (lower n y)]
    by_cases hy : (T n).A y = 0
    · simpa [f, hy] using (show 0 ≤ 4 * B y from mul_nonneg (by norm_num) (hb y))
    apply (upper n y).trans
    rw [← mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (hb y)
    have e := pow_le_pow_left₀ (mul_nonneg (T n).t_nonneg (hr y)) (trunc n y hy) 2
    norm_num at e
    exact e
  have lim : ∀ᵐ y ∂vol K, Tendsto (fun n => f n y) atTop (𝓝 ((fun _ => (0 : ℝ)) y)) := by
    apply Eventually.of_forall
    intro y
    have ht : Tendsto (fun n => (T n).t ^ 2 * (r y ^ 2 * B y)) atTop (𝓝 0) := by
      simpa using (rate.pow 2).mul_const (r y ^ 2 * B y)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => lower n y) (fun n => upper n y)
  have h := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => (0 : ℝ))
    (fun y => 4 * B y) (fun n => ((T n).intA.const_mul _).aestronglyMeasurable)
    (hi.const_mul _) dom lim
  simpa only [f, integral_const_mul, integral_zero, Test.cost, Test.energy] using h

/-- Combine the collar equation on strips with truncation of the shell
energy. Neither of the two convergence assumptions in `Approximation`
needs to be supplied. -/
theorem impossible_of_strips {s : ℕ → ℝ} {C : ℝ} {r B : Domain K → ℝ}
    (hK : IsCompact K) (hm : m ≠ 0) (hC : 0 ≤ C)
    (hs : Tendsto s atTop (𝓝 0)) (hθ : ∀ n y, (T n).θ y ≤ 1)
    (strips : ∀ n, Barrier.Cutoff (vol K) (s n) C
      (fun y => ((T n).jet y).residual))
    (rate : Tendsto (fun n => (T n).t) atTop (𝓝 0))
    (hr : 0 ≤ r) (hb : 0 ≤ B) (hi : Integrable B (vol K))
    (size : ∀ n y, (T n).A y ^ 2 ≤ r y ^ 2 * B y)
    (trunc : ∀ n y, (T n).A y ≠ 0 → (T n).t * r y ≤ 2) : False :=
  Approximation.impossible ⟨T, error_of_strips T hC hs hθ strips,
    cost_of_truncation T rate hr hb hi size trunc⟩ hK hm

end Collar
end Levi.Complement
