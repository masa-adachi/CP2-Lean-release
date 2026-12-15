import Levi.PencilParameter
import Levi.Dirichlet

/-!
# Monotone iteration for the Dirichlet truncations in Section 2

The analytic inputs are a shifted linear Dirichlet solver and interior
subsequential compactness for bounded iterates and for the exhaustion.
Comparison gives the
order properties of the iteration. The first linear solutions obtained
from the lower and upper barriers squeeze the limit at the frontier.
On the untruncated domain a harmonic height on each collar gives a
uniform boundary estimate, which passes to the exhaustion limit.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Levi.Transverse
open scoped ContDiff

/-- Interior smoothness and continuous boundary values. -/
structure TruncRegular (D : Set ℂ) (u : ℂ → ℝ) : Prop where
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ u z
  cont : ContinuousOn u (closure D)

/-- Linear boundary value problem on one fixed truncation. -/
structure ShiftedDirichlet (D : Set ℂ) (g : ℂ → ℝ) where
  solve : ℝ → (ℂ → ℝ) → ℂ → ℝ
  regular : ∀ k, 0 < k → ∀ f, TruncRegular D f → TruncRegular D (solve k f)
  boundary : ∀ k, 0 < k → ∀ f, TruncRegular D f → EqOn (solve k f) g (frontier D)
  equation : ∀ k, 0 < k → ∀ f, TruncRegular D f → ∀ z ∈ D,
    planarLap (solve k f) z - k * solve k f z = f z

/-- Only the values and Laplacians of a subsequence are used. Take q = 2
for a classical solution or q = ∞ for smooth interior compactness.
Neither a limiting equation nor a boundary assertion about H is assumed. -/
def InteriorCompact (D : Set ℂ) (P : ℂ → ℂ) (q : WithTop ℕ∞) : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ v : ℕ → ℂ → ℝ,
    (∀ n, TruncRegular D (v n)) →
    (∃ M : ℝ, ∀ n, ∀ z ∈ D, |v n z| ≤ M) →
    (∀ n, ∀ z ∈ D, planarLap (v (n+1)) z - k * v (n+1) z =
      4 * ‖P z‖ ^ 2 * Real.exp (2 * v n z) - k * v n z) →
    ∃ (H : ℂ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ z ∈ D,
      ContDiffAt ℝ q H z ∧
      Tendsto (fun i => v (σ i + 1) z) atTop (𝓝 (H z)) ∧
      Tendsto (fun i => planarLap (v (σ i + 1)) z) atTop (𝓝 (planarLap H z))

/-- Bounds for every truncation in the original chart. -/
structure ConeTruncation (D : Set ℂ) (P : ℂ → ℂ) (g : ℂ → ℝ) where
  openD : IsOpen D
  bounded : Bornology.IsBounded D
  smoothP : ∀ z ∈ D, ContDiffAt ℝ ∞ P z
  contP : ContinuousOn P (closure D)
  lo : ℂ → ℝ
  hi : ℂ → ℝ
  regLo : TruncRegular D lo
  regHi : TruncRegular D hi
  above : ∀ z ∈ closure D, lo z ≤ g z
  below : ∀ z ∈ closure D, g z ≤ hi z
  lower : ∀ z ∈ D, 4 * ‖P z‖ ^ 2 * Real.exp (2 * lo z) ≤ planarLap lo z
  upper : ∀ z ∈ D, planarLap hi z ≤ 4 * ‖P z‖ ^ 2 * Real.exp (2 * hi z)

variable {D : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} {q : WithTop ℕ∞}

namespace ConeTruncation

variable (T : ConeTruncation D P g)

/-- The shift can depend on the truncation. -/
theorem shift_exists : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ D,
    2 * (4 * ‖P z‖ ^ 2) * Real.exp (2 * T.hi z) ≤ k := by
  have hc : ContinuousOn (fun z => 2 * (4 * ‖P z‖ ^ 2) * Real.exp (2 * T.hi z)) (closure D) :=
    (continuousOn_const.mul (continuousOn_const.mul (T.contP.norm.pow 2))).mul
      (continuousOn_const.mul T.regHi.cont).rexp
  obtain ⟨k,hk⟩ := T.bounded.isCompact_closure.bddAbove_image hc
  exact ⟨max k 1,zero_lt_one.trans_le (le_max_right _ _),fun z hz =>
    (hk (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)⟩

end ConeTruncation

/-- An iteration with a fixed shift and two ordered barriers. -/
structure ConeIteration (D : Set ℂ) (P : ℂ → ℂ) (g : ℂ → ℝ)
    extends ConeTruncation D P g where
  solver : ShiftedDirichlet D g
  k : ℝ
  positive : 0 < k
  shift : ∀ z ∈ D, 2 * (4 * ‖P z‖ ^ 2) * Real.exp (2 * hi z) ≤ k

namespace ConeIteration

variable (T : ConeIteration D P g) {u v : ℂ → ℝ}

def source (u : ℂ → ℝ) (z : ℂ) := 4 * ‖P z‖ ^ 2 * Real.exp (2 * u z) - T.k * u z

def step (u : ℂ → ℝ) := T.solver.solve T.k (T.source u)

theorem regular_source (hu : TruncRegular D u) : TruncRegular D (T.source u) := by
  constructor
  · intro z hz
    exact ((contDiffAt_const.mul ((T.smoothP z hz).norm_sq ℂ)).mul
      (contDiffAt_const.mul (hu.smooth z hz)).exp).sub (contDiffAt_const.mul (hu.smooth z hz))
  · exact ((continuousOn_const.mul (T.contP.norm.pow 2)).mul
      (continuousOn_const.mul hu.cont).rexp).sub (continuousOn_const.mul hu.cont)

theorem regular_step (hu : TruncRegular D u) : TruncRegular D (T.step u) :=
  T.solver.regular T.k T.positive _ (T.regular_source hu)

theorem boundary_step (hu : TruncRegular D u) : EqOn (T.step u) g (frontier D) :=
  T.solver.boundary T.k T.positive _ (T.regular_source hu)

theorem equation_step (hu : TruncRegular D u) (z : ℂ) (hz : z ∈ D) :
    planarLap (T.step u) z - T.k * T.step u z = T.source u z :=
  T.solver.equation T.k T.positive _ (T.regular_source hu) z hz

private theorem compare (hu : TruncRegular D u) (hv : TruncRegular D v)
    (he : ∀ z ∈ D, planarLap v z - T.k * v z ≤ planarLap u z - T.k * u z)
    (ht : ∀ z ∈ frontier D, u z ≤ v z) : ∀ z ∈ D, u z ≤ v z := by
  apply linear_compare T.openD T.bounded (c := fun _ => T.k) (fun _ _ => T.positive.le)
    hu.smooth hv.smooth he
  intro p hp δ hδ
  have hc := ((hu.cont.sub hv.cont) p (frontier_subset_closure hp)).mono subset_closure
  exact hc.eventually (gt_mem_nhds ((sub_nonpos.mpr (ht p hp)).trans_lt hδ))

theorem lo_step : ∀ z ∈ D, T.lo z ≤ T.step T.lo z := by
  apply T.compare T.regLo (T.regular_step T.regLo)
  · intro z hz
    rw [T.equation_step T.regLo z hz]
    exact sub_le_sub (T.lower z hz) le_rfl
  · intro z hz
    rw [T.boundary_step T.regLo hz]
    exact T.above z (frontier_subset_closure hz)

theorem hi_step : ∀ z ∈ D, T.step T.hi z ≤ T.hi z := by
  apply T.compare (T.regular_step T.regHi) T.regHi
  · intro z hz
    rw [T.equation_step T.regHi z hz]
    exact sub_le_sub (T.upper z hz) le_rfl
  · intro z hz
    rw [T.boundary_step T.regHi hz]
    exact T.below z (frontier_subset_closure hz)

/-- Reversing order twice, once in the source term and once by the
maximum principle for Δ − k, gives an increasing iteration. -/
theorem step_mono (hu : TruncRegular D u) (hv : TruncRegular D v)
    (h : ∀ z ∈ D, u z ≤ v z) (hh : ∀ z ∈ D, v z ≤ T.hi z) :
    ∀ z ∈ D, T.step u z ≤ T.step v z := by
  apply T.compare (T.regular_step hu) (T.regular_step hv)
  · intro z hz
    rw [T.equation_step hu z hz,T.equation_step hv z hz]
    have H := Dirichlet.rhs_mono (Q := 0) (by positivity) (T.shift z hz) (h z hz) (hh z hz)
    unfold source
    linarith only [H]
  · intro z hz
    rw [T.boundary_step hu hz,T.boundary_step hv hz]

def iterate : ℕ → ℂ → ℝ
  | 0 => T.lo
  | n+1 => T.step (iterate n)

theorem bounds (n : ℕ) : TruncRegular D (T.iterate n) ∧
    ∀ z ∈ D, T.lo z ≤ T.iterate n z ∧ T.iterate n z ≤ T.hi z := by
  induction n with
  | zero => exact ⟨T.regLo,fun z hz => ⟨le_rfl,
      (T.above z (subset_closure hz)).trans (T.below z (subset_closure hz))⟩⟩
  | succ n ih =>
    have hl := T.step_mono T.regLo ih.1 (fun z hz => (ih.2 z hz).1) (fun z hz => (ih.2 z hz).2)
    have hh := T.step_mono ih.1 T.regHi (fun z hz => (ih.2 z hz).2) (fun _ _ => le_rfl)
    exact ⟨T.regular_step ih.1, fun z hz =>
      ⟨(T.lo_step z hz).trans (hl z hz),(hh z hz).trans (T.hi_step z hz)⟩⟩

theorem monotone (z : ℂ) (hz : z ∈ D) : Monotone (fun n => T.iterate n z) := by
  have hs (n : ℕ) : ∀ w ∈ D, T.iterate n w ≤ T.iterate (n+1) w := by
    induction n with
    | zero => exact T.lo_step
    | succ n ih =>
      exact T.step_mono (T.bounds n).1 (T.bounds (n+1)).1 ih
        (fun w hw => ((T.bounds (n+1)).2 w hw).2)
  exact monotone_nat_of_le_succ fun n => hs n z hz

theorem uniform_bound : ∃ M : ℝ, ∀ n, ∀ z ∈ D, |T.iterate n z| ≤ M := by
  obtain ⟨a,ha⟩ := T.bounded.isCompact_closure.bddAbove_image T.regLo.cont.abs
  obtain ⟨b,hb⟩ := T.bounded.isCompact_closure.bddAbove_image T.regHi.cont.abs
  refine ⟨max a b,fun n z hz => ?_⟩
  have hl : |T.lo z| ≤ max a b := (ha (mem_image_of_mem _ (subset_closure hz))).trans
    (le_max_left _ _)
  have hh : |T.hi z| ≤ max a b := (hb (mem_image_of_mem _ (subset_closure hz))).trans
    (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := (T.bounds n).2 z hz
  exact abs_le.mpr ⟨(abs_le.mp hl).1.trans h₁,h₂.trans (abs_le.mp hh).2⟩

theorem tendsto_sup (z : ℂ) (hz : z ∈ D) :
    Tendsto (fun n => T.iterate n z) atTop (𝓝 (⨆ n, T.iterate n z)) := by
  apply tendsto_atTop_ciSup (T.monotone z hz)
  refine ⟨T.hi z,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ((T.bounds n).2 z hz).2

/-- On the frontier both endpoint solves attain the same boundary data. -/
private theorem step_trace (hu : TruncRegular D u) (p : ℂ) (hp : p ∈ frontier D) :
    Tendsto (T.step u) (𝓝[D] p) (𝓝 (g p)) := by
  rw [← T.boundary_step hu hp]
  exact ((T.regular_step hu).cont p (frontier_subset_closure hp)).mono subset_closure

/-- The boundary condition follows by a squeeze even if the assumed
compactness is entirely interior. -/
theorem trace_of_limit (H : ℂ → ℝ)
    (hH : ∀ z ∈ D, Tendsto (fun n => T.iterate n z) atTop (𝓝 (H z))) :
    ∀ p ∈ frontier D, Tendsto H (𝓝[D] p) (𝓝 (g p)) := by
  intro p hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (T.step_trace T.regLo p hp) (T.step_trace T.regHi p hp)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    apply ge_of_tendsto ((hH z hz).comp (tendsto_add_atTop_nat 1))
    exact Eventually.of_forall fun n =>
      T.monotone z hz (show 1 ≤ n+1 from Nat.succ_le_succ (Nat.zero_le _))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    apply le_of_tendsto ((hH z hz).comp (tendsto_add_atTop_nat 1))
    exact Eventually.of_forall fun n => T.step_mono (T.bounds n).1 T.regHi
      (fun w hw => ((T.bounds n).2 w hw).2) (fun _ _ => le_rfl) z hz

/-- The full sequence converges pointwise. Its shifted equations converge
along the compact subsequence and the two shift terms cancel exactly. -/
theorem converges (hc : InteriorCompact D P q) :
    ∃ H : ℂ → ℝ,
      (∀ z ∈ D, Tendsto (fun n => T.iterate n z) atTop (𝓝 (H z))) ∧
      (∀ z ∈ D, ContDiffAt ℝ q H z) ∧
      (∀ z ∈ D, planarLap H z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * H z)) ∧
      (∀ p ∈ frontier D, Tendsto H (𝓝[D] p) (𝓝 (g p))) ∧
      ∀ z ∈ D, T.lo z ≤ H z ∧ H z ≤ T.hi z := by
  obtain ⟨H,σ,hσ,hH⟩ := hc T.k T.positive T.iterate (fun n => (T.bounds n).1) T.uniform_bound
    (fun n => T.equation_step (T.bounds n).1)
  have ht (z : ℂ) (hz : z ∈ D) : Tendsto (fun n => T.iterate n z) atTop (𝓝 (H z)) := by
    have ha := T.tendsto_sup z hz
    have he := tendsto_nhds_unique ((ha.comp (tendsto_add_atTop_nat 1)).comp hσ.tendsto_atTop)
      (hH z hz).2.1
    rwa [he] at ha
  refine ⟨H,ht,fun z hz => (hH z hz).1,?_,T.trace_of_limit H ht,?_⟩
  · intro z hz
    have hn := (ht z hz).comp hσ.tendsto_atTop
    have hl := (hH z hz).2.2.sub ((hH z hz).2.1.const_mul T.k)
    have hr := (((hn.const_mul 2).rexp).const_mul (4 * ‖P z‖ ^ 2)).sub (hn.const_mul T.k)
    have hs : planarLap H z - T.k * H z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * H z) - T.k * H z :=
      tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun i =>
        (T.equation_step (T.bounds (σ i)).1 z hz).symm))
    exact sub_left_inj.mp hs
  · intro z hz
    exact ⟨ge_of_tendsto (ht z hz) (Eventually.of_forall fun n => ((T.bounds n).2 z hz).1),
      le_of_tendsto (ht z hz) (Eventually.of_forall fun n => ((T.bounds n).2 z hz).2)⟩

end ConeIteration

/-- Existence on a fixed truncation of a larger bounded domain, with
Dirichlet data g and the quadratic bound independent of the truncation.
The shift is chosen on the compact closure of this truncation. -/
theorem cone_truncation_exists {A R : ℝ} (ha : 0 ≤ A) (hr : ∀ z ∈ D, ‖z‖ ≤ R)
    (hg : ∀ z ∈ D, ContDiffAt ℝ ∞ g z)
    (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (he : ∀ z ∈ D, |planarLap g z - 4 * ‖P z‖ ^ 2 * Real.exp (2 * g z)| ≤ 4 * A)
    {T : Set ℂ} (ho : IsOpen T) (ht : closure T ⊆ D)
    (solver : ShiftedDirichlet T g) (hc : InteriorCompact T P q) :
    ∃ H : ℂ → ℝ, (∀ z ∈ T, ContDiffAt ℝ q H z) ∧
      (∀ z ∈ T, planarLap H z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * H z)) ∧
      (∀ p ∈ frontier T, Tendsto H (𝓝[T] p) (𝓝 (g p))) ∧
      ∀ z ∈ T, |H z - g z| ≤ A * (R^2 - ‖z‖^2) := by
  obtain ⟨lo,hi,h⟩ := cone_ordered_barriers ha hr hg he
  have hd : T ⊆ D := subset_closure.trans ht
  let S : ConeTruncation T P g := {
    openD := ho
    bounded := (isBounded_iff_forall_norm_le.mpr ⟨R,hr⟩).subset hd
    smoothP := fun z hz => hp z (hd hz)
    contP := fun z hz => (hp z (ht hz)).continuousAt.continuousWithinAt
    lo := lo
    hi := hi
    regLo := ⟨fun z hz => (h z (hd hz)).smoothLo,
      fun z hz => (h z (ht hz)).smoothLo.continuousAt.continuousWithinAt⟩
    regHi := ⟨fun z hz => (h z (hd hz)).smoothHi,
      fun z hz => (h z (ht hz)).smoothHi.continuousAt.continuousWithinAt⟩
    above := fun z hz => (h z (ht hz)).lo_le
    below := fun z hz => (h z (ht hz)).le_hi
    lower := fun z hz => (h z (hd hz)).lower
    upper := fun z hz => (h z (hd hz)).upper }
  obtain ⟨k,hk,hk'⟩ := S.shift_exists
  let L : ConeIteration T P g := ⟨S,solver,k,hk,hk'⟩
  obtain ⟨H,_,hs,heq,htr,hb⟩ := L.converges hc
  refine ⟨H,hs,heq,htr,fun z hz => ?_⟩
  have he' := h z (hd hz)
  have hb' : lo z ≤ H z ∧ H z ≤ hi z := hb z hz
  rw [he'.valueLo,he'.valueHi] at hb'
  exact abs_le.mpr ⟨by linarith only [hb'.1],by linarith only [hb'.2]⟩

/-- A smooth reference density solving the equation on the collars.
The positive height y is harmonic there and tends to zero at the boundary.
Its continuous extension into the compact core need not be harmonic. -/
structure ConeCollar (D : Set ℂ) (P : ℂ → ℂ) (g : ℂ → ℝ) where
  K : Set ℂ
  compact : IsCompact K
  inside : K ⊆ D
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ g z
  exactOn : ∀ z ∈ D, z ∉ K → planarLap g z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * g z)
  y : ℂ → ℝ
  positive : ∀ z ∈ D, 0 < y z
  cont : ContinuousOn y D
  regular : ∀ z ∈ D, z ∉ K → ContDiffAt ℝ ∞ y z
  harmonic : ∀ z ∈ D, z ∉ K → planarLap y z = 0
  trace : ∀ p ∈ frontier D, Tendsto y (𝓝[D] p) (𝓝 0)

namespace ConeCollar
variable (C : ConeCollar D P g)

private theorem lap_scaled {y : ℂ → ℝ} {z : ℂ} (hy : ContDiffAt ℝ ∞ y z) (b : ℝ) :
    planarLap (fun t => b * y t) z = b * planarLap y z := by
  have h (v : ℂ) :
      fderiv ℝ (fun t => fderiv ℝ (fun s => b * y s) t v) z =
      b • fderiv ℝ (fun t => fderiv ℝ y t v) z := by
    have hd := ((hy.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v))).differentiableAt (by simp)
    rw [← fderiv_const_mul hd]
    apply EventuallyEq.fderiv_eq
    filter_upwards [(hy.of_le (m := 1) (by simp)).eventually (by simp)] with t ht
    rw [fderiv_const_mul (ht.differentiableAt le_rfl)]
    rfl
  rw [planarLap,h,h,planarLap,mul_add]
  rfl

/-- Fix a single comparison constant on the compact core. -/
theorem core_bound (M : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ C.K, M ≤ b * C.y z := by
  have hc : ContinuousOn (fun z => M / C.y z) C.K :=
    continuousOn_const.div (C.cont.mono C.inside) (fun z hz => (C.positive z (C.inside hz)).ne')
  obtain ⟨b,hb⟩ := C.compact.bddAbove_image hc
  refine ⟨max b 0, le_max_right _ _, fun z hz => ?_⟩
  exact (div_le_iff₀ (C.positive z (C.inside hz))).mp
    ((hb (mem_image_of_mem _ hz)).trans (le_max_left _ _))

/-- The bound on the core and the common boundary values give the
uniform estimate |H−g| ≤ b y by linear comparison on the cut collar. -/
theorem estimate {T : Set ℂ} (ho : IsOpen T) (ht : closure T ⊆ D)
    (hb : Bornology.IsBounded D) {H : ℂ → ℝ}
    (hs : ∀ z ∈ T, ContDiffAt ℝ ∞ H z)
    (he : ∀ z ∈ T, planarLap H z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * H z))
    (htr : ∀ p ∈ frontier T, Tendsto H (𝓝[T] p) (𝓝 (g p)))
    {b : ℝ} (hpos : 0 ≤ b) (hcore : ∀ z ∈ T, z ∈ C.K → |H z - g z| ≤ b * C.y z) :
    ∀ z ∈ T, |H z - g z| ≤ b * C.y z := by
  let V := T \ C.K
  have hv : IsOpen V := ho.inter C.compact.isClosed.isOpen_compl
  have vt : V ⊆ T := diff_subset
  have td : T ⊆ D := subset_closure.trans ht
  let c := fun w => liouvilleSecant (4 * ‖P w‖ ^ 2) (g w) (H w)
  have hc (w : ℂ) : 0 ≤ c w := liouvilleSecant_nonneg (by positivity) _ _
  have hreg (w) (hw : w ∈ V) := (hs w hw.1).sub (C.smooth w (td hw.1))
  intro z hz
  by_cases hK : z ∈ C.K
  · exact hcore z hz hK
  refine linear_barrier hv (hb.subset (vt.trans td)) (fun w _ => hc w) hreg
    (fun w hw => (contDiffAt_const (c := b)).mul (C.regular w (td hw.1) hw.2))
    ?_ ?_ z ⟨hz,hK⟩
  · intro w hw
    have hd := td hw.1
    unfold c
    rw [planarLap_sub (hs w hw.1) (C.smooth w hd), he w hw.1,C.exactOn w hd hw.2,
      liouvilleSecant_mul,mul_sub,sub_self,abs_zero,lap_scaled (C.regular w hd hw.2),
      C.harmonic w hd hw.2,mul_zero,sub_zero]
    exact mul_nonneg (hc w) (mul_nonneg hpos (C.positive w hd).le)
  · intro p hp δ hδ
    have hp' : p ∈ closure T := closure_mono vt (frontier_subset_closure hp)
    have pd := ht hp'
    have hg : Tendsto g (𝓝[V] p) (𝓝 (g p)) := (C.smooth _ pd).continuousAt.continuousWithinAt
    have hy : Tendsto C.y (𝓝[V] p) (𝓝 (C.y p)) := (C.cont p pd).mono (vt.trans td)
    by_cases h : p ∈ T
    · have hk : p ∈ C.K := by
        by_contra h'
        rw [hv.frontier_eq] at hp
        exact hp.2 ⟨h,h'⟩
      have hH : Tendsto H (𝓝[V] p) (𝓝 (H p)) := (hs _ h).continuousAt.continuousWithinAt
      exact (((hH.sub hg).abs).sub (hy.const_mul b)).eventually
        (gt_mem_nhds ((sub_nonpos.mpr (hcore p h hk)).trans_lt hδ))
    · have hH := (htr p (by rw [ho.frontier_eq]; exact ⟨hp',h⟩)).mono_left (nhdsWithin_mono _ vt)
      have ht' := ((hH.sub hg).abs).sub (hy.const_mul b)
      rw [sub_self,abs_zero] at ht'
      exact ht'.eventually (gt_mem_nhds
        ((sub_nonpos.mpr (mul_nonneg hpos (C.positive p pd).le)).trans_lt hδ))

end ConeCollar

/-- Interior elliptic compactness for solutions on an exhaustion. The
quadratic barriers give the uniform bound relative to g. The conclusion
of this hypothesis only expresses convergence, with no equation for H. -/
def ExhaustionCompact (D : Set ℂ) (P : ℂ → ℂ) (g : ℂ → ℝ)
    (T : ℕ → Set ℂ) : Prop :=
  ∀ v : ℕ → ℂ → ℝ,
    (∀ n, ∀ z ∈ T n, ContDiffAt ℝ ∞ (v n) z) →
    (∀ n, ∀ z ∈ T n, planarLap (v n) z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * v n z)) →
    (∃ M : ℝ, ∀ n, ∀ z ∈ T n, |v n z - g z| ≤ M) →
    ∃ (H : ℂ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ z ∈ D,
      ContDiffAt ℝ ∞ H z ∧ Tendsto (fun i => v (σ i) z) atTop (𝓝 (H z)) ∧
      Tendsto (fun i => planarLap (v (σ i)) z) atTop (𝓝 (planarLap H z))

/-- A smooth solution of the reduced equation with the prescribed limiting
profile. The boundary condition concerns the finite difference of two
functions that may both diverge. -/
structure ReducedSolution (D : Set ℂ) (P : ℂ → ℂ) (g H : ℂ → ℝ) : Prop where
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ H z
  equation : ∀ z ∈ D, planarLap H z = 4 * ‖P z‖ ^ 2 * Real.exp (2 * H z)
  trace : ∀ p ∈ frontier D, Tendsto (fun z => H z - g z) (𝓝[D] p) (𝓝 0)

theorem ReducedSolution.unique {H J : ℂ → ℝ} (hH : ReducedSolution D P g H)
    (hJ : ReducedSolution D P g J) (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    EqOn H J D := by
  apply cone_unique ho hb hH.smooth hJ.smooth hH.equation hJ.equation
  intro p hp
  simpa only [sub_zero,sub_sub_sub_cancel_right] using (hH.trace p hp).sub (hJ.trace p hp)

/-- Exhaust the domain by open truncations, solve on each using the linear
Dirichlet solver, and pass to a subsequence given by interior compactness.
The same constant b works for the boundary estimate on the whole domain. -/
theorem cone_exhaustion_exists (C : ConeCollar D P g) (hb : Bornology.IsBounded D)
    (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (T : ℕ → Set ℂ) (ho : ∀ n, IsOpen (T n)) (ht : ∀ n, closure (T n) ⊆ D)
    (hex : ∀ z ∈ D, ∀ᶠ n in atTop, z ∈ T n)
    (solver : ∀ n, ShiftedDirichlet (T n) g)
    (hc : ∀ n, InteriorCompact (T n) P ∞)
    (he : ExhaustionCompact D P g T) :
    ∃ H, ReducedSolution D P g H ∧ ∃ b : ℝ, 0 ≤ b ∧
      ∀ z ∈ D, |H z - g z| ≤ b * C.y z := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨A,ha,hA⟩ := cone_core_residual C.compact C.inside
    (fun z hz => (hp z (C.inside hz)).continuousAt.continuousWithinAt) C.smooth C.exactOn
  choose v hs hΔ htr hbound using fun n =>
    cone_truncation_exists ha.le hR C.smooth hp hA (ho n) (ht n) (solver n) (hc n)
  have hm (n) (z) (hz : z ∈ T n) : |v n z - g z| ≤ A * R^2 :=
    (hbound n z hz).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) ha.le)
  obtain ⟨b,hb',hcore⟩ := C.core_bound (A * R^2)
  have hy (n) := C.estimate (ho n) (ht n) hb (hs n) (hΔ n) (htr n) hb'
    (fun z hz hk => (hm n z hz).trans (hcore z hk))
  obtain ⟨H,σ,hσ,hH⟩ := he v hs hΔ ⟨_,hm⟩
  have hlim (z) (hz : z ∈ D) : |H z - g z| ≤ b * C.y z := by
    apply le_of_tendsto (((hH z hz).2.1.sub_const (g z)).abs)
    exact (hσ.tendsto_atTop.eventually (hex z hz)).mono (fun i hi => hy (σ i) z hi)
  refine ⟨H,⟨fun z hz => (hH z hz).1,?_,?_⟩,b,hb',hlim⟩
  · intro z hz
    have huv := (((hH z hz).2.1.const_mul 2).rexp).const_mul (4 * ‖P z‖ ^ 2)
    exact tendsto_nhds_unique (hH z hz).2.2 (huv.congr'
      ((hσ.tendsto_atTop.eventually (hex z hz)).mono fun i hi => (hΔ _ z hi).symm))
  · intro p hp'
    have hty := (C.trace p hp').const_mul b
    rw [mul_zero] at hty
    have hd : ∀ᶠ z in 𝓝[D] p, z ∈ D := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun z => -(b * C.y z)) (𝓝[D] p) (𝓝 0) by simpa using hty.neg) hty
      (hd.mono fun z hz => (abs_le.mp (hlim z hz)).1)
      (hd.mono fun z hz => (abs_le.mp (hlim z hz)).2)

namespace ConeCollar
variable (C : ConeCollar D P g)

/-- The actual height truncations from Section 2. -/
def truncate (ε : ℝ) := {z | z ∈ D ∧ ε < C.y z}

theorem open_truncate (ho : IsOpen D) (ε : ℝ) : IsOpen (C.truncate ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (ho.mem_nhds hz.1)
    (((C.cont z hz.1).continuousAt (ho.mem_nhds hz.1)).eventually (lt_mem_nhds hz.2))

theorem closure_truncate (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {ε : ℝ} (hε : 0 < ε) : closure (C.truncate ε) ⊆ D := by
  have hc := compact_positive_levels ho hb C.cont
    (fun p hp _ hδ => (C.trace p hp).eventually (gt_mem_nhds hδ)) ε hε
  have hsub : C.truncate ε ⊆ {z | z ∈ D ∧ ε ≤ C.y z} := fun _ hz => ⟨hz.1,hz.2.le⟩
  exact (closure_minimal hsub hc.isClosed).trans (fun _ hz => hz.1)

/-- The solution is unique on the open domain, irrespective of the
sequence of positive collar heights tending to zero. -/
theorem solve (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (solver : ∀ n, ShiftedDirichlet (C.truncate (ε n)) g)
    (hc : ∀ n, InteriorCompact (C.truncate (ε n)) P ∞)
    (he : ExhaustionCompact D P g (fun n => C.truncate (ε n))) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D, |H z - g z| ≤ b * C.y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D := by
  have hi (z) (hz : z ∈ D) : ∀ᶠ n in atTop, z ∈ C.truncate (ε n) :=
    (hzero.eventually (gt_mem_nhds (C.positive z hz))).mono (fun _ hn => ⟨hz,hn⟩)
  obtain ⟨H,hH,he'⟩ := cone_exhaustion_exists C hb hp _
    (fun n => C.open_truncate ho (ε n)) (fun n => C.closure_truncate ho hb (hε n))
    hi solver hc he
  exact ⟨H,hH,he',fun _ hJ => hH.unique hJ ho hb⟩

end ConeCollar
end Levi.ConePencil
