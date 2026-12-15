import Levi.CutRealization
import Levi.ProjectiveWeight
import Levi.GradientSymbol

/-!
# Geometry needed before using the analytic estimates of §6

The pointwise frame data do not contain any assumptions of finite
energy or small gradients of an exhaustion. The two continuous functions
can be smooth metric norms dominating the frame norms, which may use a
measurable choice of unitary coframes.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement
open Levi.Forms Levi.Combined Levi.Integration

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {S : Initial B K} {Δ N : Operator} {u : P → ℝ}
  {R W : Type} [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]

def Initial.rootWeight (S : Initial B K) (x : P) := Real.sqrt (1 + S.E x)

theorem Initial.root_sq (S : Initial B K) (y : Domain K) :
    S.rootWeight y.val ^ 2 = 1 + S.E y.val :=
  Real.sq_sqrt (add_nonneg zero_le_one (S.nonneg y.val y.property))

def Initial.pairCost (S : Initial B K) (a b : P → ℝ) (x : P) :=
  (S.rootWeight x * a x)^2 + (b x)^2

structure FrameField (S : Initial B K) (Δ : Operator) (u : P → ℝ) (R W : Type)
    [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W] where
  jet : Domain K → Jet
  frame : ∀ y, Frame R W (jet y)
  rep : ∀ y w, ‖(frame y).rep w‖ ≤ ‖w‖
  trace : ∀ y, (jet y).P.trace = Δ u y.val + S.Q y.val
  length : ∀ y, (jet y).l^2 * (jet y).β.mass = S.E y.val * Real.exp (2 * u y.val)
  bound : ℝ
  core : ℝ
  core_nonneg : 0 ≤ core
  cover : ∀ y, Nonempty (Adapted (frame y) (S.rootWeight y.val) bound) ∨
    (S.rootWeight y.val * ‖(frame y).ev (frame y).xi‖ ≤ core ∧ |(jet y).density| ≤ core)
  a : P → ℝ
  b : P → ℝ
  contA : ContinuousOn a Kᶜ
  contB : ContinuousOn b Kᶜ
  valA : ∀ y, ‖(frame y).ev (frame y).η‖ ≤ a y.val
  valD : ∀ y, ‖(frame y).ev ((frame y).D.d (frame y).η)‖ ≤ b y.val
  measA : AEStronglyMeasurable (fun y => (S.rootWeight y.val * ‖(frame y).ev (frame y).η‖)^2) (vol K)
  measB : AEStronglyMeasurable (fun y => ‖(frame y).ev ((frame y).D.d (frame y).η)‖^2) (vol K)
  measXi : AEStronglyMeasurable (fun y => S.rootWeight y.val * ‖(frame y).ev (frame y).xi‖) (vol K)
  measD : AEStronglyMeasurable (fun y => (jet y).density) (vol K)

namespace FrameField
variable (T : FrameField S Δ u R W)

def FinitePair : Prop :=
  Integrable (fun y : Domain K => S.pairCost T.a T.b y.val) (vol K)

def weighted (hi : T.FinitePair) : Weighted (vol K) R W where
  jet := T.jet
  frame := T.frame
  rep := T.rep
  m y := S.rootWeight y.val
  mpos _ := Real.sqrt_nonneg _
  K := T.bound
  core := T.core
  core_nonneg := T.core_nonneg
  cover := T.cover
  intA := by
    apply Integrable.mono' hi T.measA
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (T.valA y) (Real.sqrt_nonneg _)) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  intD := by
    apply Integrable.mono' hi T.measB
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (T.valD y) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  measXi := T.measXi
  measD := T.measD

theorem matches_metric {k : ℝ} (hi : T.FinitePair) (c : MetricCutoffs K S.rootWeight)
    (r : CutRealization k (T.weighted hi) c) :
    Manuscript.MatchesMetric S Δ u (r.toMetricData (fun _ => rfl)) :=
  ⟨T.trace,T.length,S.root_sq⟩

end FrameField

theorem Background.plaque_energies (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hn : GradientIdentity Δ N) (L : BoxDivergence D) :
    BoxEnergy B K (fun i => D.plaqueQ K j χ i u) :=
  D.box_energy h hk A hu (h.controlsGradient_of_divFlux L.c hn L.smooth
    L.elliptic L.cont L.divergence) L

end Levi.CP2
