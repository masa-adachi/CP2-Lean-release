import Levi.Transverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Part V, p. 7. An ordered linear solver gives a nonlinear weak solution

Fix one relatively compact exhaustion domain. `X` can be its point set, `μ` its
volume measure, and `regular` the functions smooth up to the boundary. The
solver for `-Δ + k` with zero Dirichlet data only has obligations on right hand
sides arising from regular inputs in the barrier interval. It need not be
continuous on the space of all functions. The boundary comparison principle
enters via the order and barrier fields. Test functions and their negative
Laplacians are prescribed integrable functions.

The conclusion is weak with respect to the specified tests. It neither asserts
elliptic regularity nor constructs a linear solver. To retain a weak boundary
condition one can use smooth test functions vanishing on the boundary and
the corresponding Green identity. Compactly supported interior tests alone
do not encode a boundary value.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Levi.Dirichlet

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Right hand side for the linear Dirichlet solve at the previous iterate. -/
def rhs (Q E : X → ℝ) (k : ℝ) (v : X → ℝ) : X → ℝ :=
  fun x => Q x + k * v x - E x * Real.exp (2 * v x)

/-- Pointwise upper secant bound, using the tangent line at the upper
argument. The lower endpoint can be arbitrarily negative. -/
theorem rhs_mono {Q E k u v b : ℝ} (he : 0 ≤ E) (hk : 2 * E * Real.exp (2 * b) ≤ k)
    (hu : u ≤ v) (hv : v ≤ b) :
    Q + k * u - E * Real.exp (2 * u) ≤ Q + k * v - E * Real.exp (2 * v) := by
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * u - 2 * v))
    (Real.exp_pos (2 * v)).le
  rw [← Real.exp_add, add_sub_cancel] at ha
  have hkv : 2 * E * Real.exp (2 * v) ≤ k :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 2*v ≤ 2*b))
      (mul_nonneg (by linarith) he)).trans hk
  linarith only [mul_le_mul_of_nonneg_left ha he,
    mul_le_mul_of_nonneg_right hkv (sub_nonneg.mpr hu)]

/-- Linear solver data on a fixed domain. The constant `B` bounds the two
barriers and the corresponding right hand sides. It may depend on the domain. -/
structure Data (μ : Measure X) (I : Type*) where
  lo : X → ℝ
  hi : X → ℝ
  Q : X → ℝ
  E : X → ℝ
  k : ℝ
  B : ℝ
  order : lo ≤ hi
  nonneg : ∀ x, 0 ≤ E x
  shift : ∀ x, 2 * E x * Real.exp (2 * hi x) ≤ k
  bounds : ∀ x, -B ≤ lo x ∧ hi x ≤ B ∧ -B ≤ rhs Q E k lo x ∧ rhs Q E k hi x ≤ B
  regular : (X → ℝ) → Prop
  regLo : regular lo
  regHi : regular hi
  meas : ∀ v, regular v → AEStronglyMeasurable v μ
  measRhs : ∀ v, regular v → AEStronglyMeasurable (rhs Q E k v) μ
  solve : (X → ℝ) → X → ℝ
  preserve : ∀ v, regular v → v ∈ Set.Icc lo hi → regular (solve (rhs Q E k v))
  comparison : ∀ v w, regular v → regular w → v ∈ Set.Icc lo hi → w ∈ Set.Icc lo hi →
    rhs Q E k v ≤ rhs Q E k w → solve (rhs Q E k v) ≤ solve (rhs Q E k w)
  lower : lo ≤ solve (rhs Q E k lo)
  upper : solve (rhs Q E k hi) ≤ hi
  test : I → X → ℝ
  negLap : I → X → ℝ
  intTest : ∀ i, Integrable (test i) μ
  intLap : ∀ i, Integrable (negLap i) μ
  linearTest : ∀ v, regular v → v ∈ Set.Icc lo hi → ∀ i,
    (∫ x, (solve (rhs Q E k v) x * (negLap i x + k * test i x) -
       rhs Q E k v x * test i x) ∂μ) = 0

namespace Data

variable (D : Data μ I)

def step (v : X → ℝ) := D.solve (rhs D.Q D.E D.k v)

def iterate : ℕ → X → ℝ
  | 0 => D.lo
  | n + 1 => D.step (iterate n)

theorem increasing_rhs {v w : X → ℝ} (h : v ≤ w) (hw : w ≤ D.hi) :
    rhs D.Q D.E D.k v ≤ rhs D.Q D.E D.k w :=
  fun x => rhs_mono (D.nonneg x) (D.shift x) (h x) (hw x)

theorem ordered_step {v w : X → ℝ}
    (hv : D.regular v ∧ v ∈ Set.Icc D.lo D.hi)
    (hw : D.regular w ∧ w ∈ Set.Icc D.lo D.hi) (h : v ≤ w) :
    D.step v ≤ D.step w :=
  D.comparison v w hv.1 hw.1 hv.2 hw.2 (D.increasing_rhs h hw.2.2)

theorem iterate_bounds (n : ℕ) :
    D.regular (D.iterate n) ∧ D.iterate n ∈ Set.Icc D.lo D.hi := by
  induction n with
  | zero => exact ⟨D.regLo, le_rfl, D.order⟩
  | succ n ih =>
    exact ⟨D.preserve _ ih.1 ih.2,
      D.lower.trans (D.ordered_step ⟨D.regLo, le_rfl, D.order⟩ ih ih.2.1),
      (D.ordered_step ih ⟨D.regHi, D.order, le_rfl⟩ ih.2.2).trans D.upper⟩

theorem iterate_mono : Monotone D.iterate := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact D.lower
  | succ n ih => exact D.ordered_step (D.iterate_bounds n) (D.iterate_bounds (n + 1)) ih

/-- The pointwise supremum of the iterates. -/
def limit (x : X) : ℝ := ⨆ n, D.iterate n x

theorem iterate_tendsto (x : X) :
    Tendsto (fun n => D.iterate n x) atTop (𝓝 (D.limit x)) := by
  refine tendsto_atTop_ciSup (fun _ _ h => D.iterate_mono h x) ⟨D.hi x, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (D.iterate_bounds n).2.2 x

theorem limit_bounds : D.limit ∈ Set.Icc D.lo D.hi :=
  ⟨fun x => ge_of_tendsto (D.iterate_tendsto x)
       (Eventually.of_forall fun n => (D.iterate_bounds n).2.1 x),
    fun x => le_of_tendsto (D.iterate_tendsto x)
       (Eventually.of_forall fun n => (D.iterate_bounds n).2.2 x)⟩

theorem limit_measurable : AEStronglyMeasurable D.limit μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => D.meas _ (D.iterate_bounds n).1) (Eventually.of_forall D.iterate_tendsto)

/-- Integrand in the test for `-Δu = Q - E exp(2u)`. -/
def weakIntegrand (u : X → ℝ) (i : I) : X → ℝ :=
  fun x => u x * D.negLap i x - (D.Q x - D.E x * Real.exp (2 * u x)) * D.test i x

/-- The shifted linear equations converge to the unshifted nonlinear weak
equation. The limit is not assumed to belong to the regularity class. -/
theorem weak_limit (i : I) :
    Integrable (D.weakIntegrand D.limit i) μ ∧
    (∫ x, D.weakIntegrand D.limit i x ∂μ) = 0 := by
  let L := fun x => D.negLap i x + D.k * D.test i x
  have hL : Integrable L μ := (D.intLap i).add ((D.intTest i).const_mul _)
  let F : ℕ → X → ℝ := fun n x => D.iterate (n + 1) x * L x -
    rhs D.Q D.E D.k (D.iterate n) x * D.test i x
  let M := fun x => D.B * |L x| + D.B * |D.test i x|
  have hM : Integrable M μ :=
    (hL.abs.const_mul _).add ((D.intTest i).abs.const_mul _)
  have hm : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    ((D.meas _ (D.iterate_bounds (n+1)).1).mul hL.1).sub
      ((D.measRhs _ (D.iterate_bounds n).1).mul (D.intTest i).1)
  have hb (n : ℕ) (x : X) : ‖F n x‖ ≤ M x := by
    have hu := (D.iterate_bounds (n + 1)).2
    have hv := (D.iterate_bounds n).2
    obtain ⟨h₁, h₂, h₃, h₄⟩ := D.bounds x
    have hab : |D.iterate (n+1) x| ≤ D.B :=
      abs_le.mpr ⟨h₁.trans (hu.1 x), (hu.2 x).trans h₂⟩
    have har : |rhs D.Q D.E D.k (D.iterate n) x| ≤ D.B :=
      abs_le.mpr ⟨h₃.trans (D.increasing_rhs hv.1 hv.2 x),
        (D.increasing_rhs hv.2 le_rfl x).trans h₄⟩
    unfold F M
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
      (mul_le_mul_of_nonneg_right har (abs_nonneg _))
  have ht (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (D.weakIntegrand D.limit i x)) := by
    have h := D.iterate_tendsto x
    have h' := h.comp (tendsto_add_atTop_nat 1)
    have hr := ((tendsto_const_nhds (x := D.Q x)).add (h.const_mul D.k)).sub
      (((h.const_mul 2).rexp).const_mul (D.E x))
    have he : D.weakIntegrand D.limit i x = D.limit x * L x -
        rhs D.Q D.E D.k D.limit x * D.test i x := by
      unfold weakIntegrand L rhs
      ring
    rw [he]
    exact (h'.mul_const (L x)).sub (hr.mul_const (D.test i x))
  have hi : Integrable (D.weakIntegrand D.limit i) μ := by
    refine hM.mono' (aestronglyMeasurable_of_tendsto_ae _ hm
      (Eventually.of_forall ht)) (Eventually.of_forall fun x => ?_)
    exact le_of_tendsto (ht x).norm (Eventually.of_forall fun n => hb n x)
  refine ⟨hi, ?_⟩
  have hd := tendsto_integral_of_dominated_convergence M hm hM
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht)
  have hz (n : ℕ) : (∫ x, F n x ∂μ) = 0 :=
    D.linearTest _ (D.iterate_bounds n).1 (D.iterate_bounds n).2 i
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr (fun n => (hz n).symm))

theorem weak_exists :
    ∃ u ∈ Set.Icc D.lo D.hi, AEStronglyMeasurable u μ ∧
      ∀ i, Integrable (D.weakIntegrand u i) μ ∧ (∫ x, D.weakIntegrand u i x ∂μ) = 0 :=
  ⟨D.limit, D.limit_bounds, D.limit_measurable, D.weak_limit⟩

end Data
section BarrierConstruction

/-- Negative constant plus a compactly supported correction in Part V, p. 6.
Here R = Q₀ - 1 + A on Y and is extended by zero on K. -/
def forcing (A c : ℝ) (χ R : X → ℝ) : X → ℝ :=
  fun x => -A + c * (χ x * R x)

/-- A nonintegrable positive tail forces one cutoff to have sufficient mass.
Normalization gives a forcing with vanishing mean on the *whole* ambient
space, also when the deleted set has positive volume. Pointwise convergence
of the products suffices since each product vanishes on the deleted set. -/
theorem forcing_exists [IsFiniteMeasure μ]
    {R : X → ℝ} {χ : ℕ → X → ℝ} {A : ℝ}
    (hvol : 0 < μ.real Set.univ) (hA : 0 < A)
    (hr : ∀ x, 0 ≤ R x) (hinf : ¬ Integrable R μ)
    (hχ : ∀ n x, χ n x ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ n, Integrable (fun x => χ n x * R x) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x * R x) atTop (𝓝 (R x))) :
    ∃ n c, 0 < c ∧ c < 1 ∧ Integrable (forcing A c (χ n) R) μ ∧
      (∫ x, forcing A c (χ n) R x ∂μ) = 0 ∧
      ∀ x, 1 ≤ (R x + 1 - A) - forcing A c (χ n) R x := by
  let M := A * μ.real Set.univ
  have hM : 0 < M := mul_pos hA hvol
  have hex : ∃ n, M < ∫ x, χ n x * R x ∂μ := by
    by_contra! hn
    exact hinf (Levi.Transverse.finite_energy_of_limit hi
      (fun n x => mul_nonneg (hχ n x).1 (hr x)) hn ht)
  obtain ⟨n, hn⟩ := hex
  let I₀ := ∫ x, χ n x * R x ∂μ
  have hp : 0 < I₀ := hM.trans hn
  let c := M / I₀
  have hc : 0 < c := div_pos hM hp
  have hc' : c < 1 := (div_lt_one hp).mpr hn
  refine ⟨n, c, hc, hc', (integrable_const _).add ((hi n).const_mul c), ?_, ?_⟩
  · unfold forcing
    rw [integral_add (integrable_const _) ((hi n).const_mul c),
      integral_const, smul_eq_mul, integral_const_mul]
    change μ.real Set.univ * -A + M / I₀ * I₀ = 0
    rw [div_mul_cancel₀ _ hp.ne']
    unfold M
    ring
  · intro x
    have hle := mul_le_of_le_one_left (hr x) (hχ n x).2
    have hle' := mul_le_of_le_one_left (mul_nonneg (hχ n x).1 (hr x)) hc'.le
    unfold forcing
    linarith

omit [MeasurableSpace X]

/-- Shift a lower potential whose forcing has positive ratio to E.
The hypothesis `δ * E ≤ W` is supplied on the collar by the limiting ratio
and on the compact core by positivity. `W = Δψ + Q₀`. -/
theorem lower_shift {E W ψ : X → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (hE : ∀ x, 0 ≤ E x) (hψ : ∀ x, ψ x ≤ B)
    (hW : ∀ x, δ * E x ≤ W x) :
    ∃ C : ℝ, ∀ x, ψ x - C ≤ 0 ∧ 0 ≤ W x - E x * Real.exp (2 * (ψ x - C)) := by
  refine ⟨max B (B - Real.log δ / 2), fun x => ?_⟩
  have h := hψ x
  refine ⟨sub_nonpos.mpr (h.trans (le_max_left _ _)), sub_nonneg.mpr ?_⟩
  have he : Real.exp (2 * (ψ x - max B (B - Real.log δ / 2))) ≤ δ := by
    apply (Real.le_log_iff_exp_le hδ).mp
    linarith [le_max_right B (B - Real.log δ / 2)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right he (hE x)).trans (hW x)

/-- Shift an upper potential, allowing E to have zeros. It suffices that
W ≤ 0 there and that W/E be bounded above where W is positive. -/
theorem upper_shift {E W ψ : X → ℝ} {D B : ℝ}
    (hD : 0 < D) (hE : ∀ x, 0 ≤ E x) (hψ : ∀ x, -B ≤ ψ x)
    (hW : ∀ x, W x ≤ D * E x) :
    ∃ C : ℝ, ∀ x, 0 ≤ ψ x + C ∧ W x - E x * Real.exp (2 * (ψ x + C)) ≤ 0 := by
  refine ⟨max B (B + Real.log D / 2), fun x => ?_⟩
  have h := hψ x
  refine ⟨by linarith [le_max_left B (B + Real.log D / 2)], sub_nonpos.mpr ?_⟩
  have he : D ≤ Real.exp (2 * (ψ x + max B (B + Real.log D / 2))) := by
    apply (Real.log_le_iff_le_exp hD).mp
    linarith [le_max_right B (B + Real.log D / 2)]
  rw [mul_comm]
  exact (hW x).trans (mul_le_mul_of_nonneg_right he (hE x))

end BarrierConstruction

end Levi.Dirichlet
end
