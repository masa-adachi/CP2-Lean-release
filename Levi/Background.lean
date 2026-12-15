import Levi.ReferenceMetric
import Levi.FrameChange
import Levi.PartitionGerm

/-!
# Geometric inputs for the reference metric

A background metric and a Laplacian act on ordinary functions. None of the
fields refers to a deleted set, a Poincaré density, or a glued metric.
The last linear map pairs the gradient of a test function with the
pullback of a transverse covector.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

abbrev SmoothScalarAt (f : P → ℝ) (x : P) :=
  ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ f x

structure Background {I : Type*} (B : Boxes P I) (Δ : Operator) where
  b : I → P → ℝ
  a : I → P → ℝ
  mass : P → ℝ
  trace : P → ℝ
  mixed : I → (P → ℝ) → P → (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ
  smooth_b : ∀ i x, x ∈ (B.e i).source → SmoothScalarAt (b i) x
  change : ∀ i j x, x ∈ (B.e i).source → x ∈ (B.e j).source →
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g (B.t i x) → (∀ᶠ y in 𝓝 x, B.t j y = g (B.t i y)) →
    b i x = b j x + Real.log ‖deriv g (B.t i x)‖
  pos : ∀ i x, x ∈ (B.e i).source → 0 < a i x
  cont_a : ∀ i x, x ∈ (B.e i).source → ContinuousAt (a i) x
  cont_mass : Continuous mass
  nonneg : ∀ x, 0 ≤ mass x
  smooth_trace : ∀ x, SmoothScalarAt trace x
  mass_eq : ∀ i x, x ∈ (B.e i).source → mass x = a i x * Real.exp (2 * b i x)
  trace_eq : ∀ i x, x ∈ (B.e i).source → trace x = Δ (b i) x
  smooth : ∀ f x, SmoothScalarAt f x → SmoothScalarAt (Δ f) x
  germ : ∀ f g x, f =ᶠ[𝓝 x] g → Δ f x = Δ g x
  add : ∀ f g x, SmoothScalarAt f x → SmoothScalarAt g x →
    Δ (fun y => f y + g y) x = Δ f x + Δ g x
  pull : ∀ i x, x ∈ (B.e i).source → ∀ g : ℂ → ℝ, ContDiffAt ℝ ∞ g (B.t i x) →
    Δ (fun y => g (B.t i y)) x = a i x * planarLap g (B.t i x)
  mixed_cont : ∀ i w x, x ∈ (B.e i).source → SmoothScalarAt w x →
    ContinuousAt (mixed i w) x
  product : ∀ i w x, x ∈ (B.e i).source → SmoothScalarAt w x →
    ∀ g : ℂ → ℝ, ContDiffAt ℝ ∞ g (B.t i x) →
    Δ (fun y => w y * g (B.t i y)) x =
      w x * Δ (fun y => g (B.t i y)) x + 2 * mixed i w x (fderiv ℝ g (B.t i x)) +
      g (B.t i x) * Δ w x

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I} {Δ : Operator}
namespace Background
variable (D : Background B Δ)

include D in
theorem sum {n : ℕ} {f : Fin n → P → ℝ} (h : ∀ l, SmoothScalarAt (f l) x) :
    Δ (fun y => ∑ l, f l y) x = ∑ l, Δ (f l) x := by
  classical
  have h0 : SmoothScalarAt (fun _ => 0) x := contMDiffAt_const
  have he := D.add _ _ _ h0 h0
  simp only [add_zero] at he
  suffices ∀ s : Finset (Fin n), Δ (fun y => ∑ l ∈ s, f l y) x = ∑ l ∈ s, Δ (f l) x from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    linarith
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [D.add _ _ _ (h a) (contMDiffAt_finset_sum (fun l _ => h l)),ih]

theorem log_change (A : Transition B K i j x) (hi : x ∈ (B.e i).source)
    (hj : x ∈ (B.e j).source) :
    ∀ᶠ y in 𝓝 x, D.b i y = D.b j y + Real.log ‖deriv A.G (B.t i y)‖ := by
  have ht : ContinuousAt (B.t i) x := ((B.e i).continuousAt hi).snd
  filter_upwards [(B.e i).open_source.mem_nhds hi,(B.e j).open_source.mem_nhds hj,
    ht.preimage_mem_nhds (A.openU.mem_nhds A.atU),eventually_eventually_nhds.mpr A.coord]
    with y hi' hj' hu he
  exact D.change i j y hi' hj' A.G (A.hol _ hu) he

def Q (r : P → ℝ) (y : P) := D.trace y + Δ r y
def E (r : P → ℝ) (y : P) := D.mass y * Real.exp (2 * r y)

theorem Q_eq {r : P → ℝ} (hr : SmoothScalarAt r x) (hi : x ∈ (B.e i).source) :
    D.Q r x = Δ (fun y => D.b i y + r y) x := by
  rw [Q,D.trace_eq i x hi,D.add _ _ _ (D.smooth_b i x hi) hr]

theorem cont_E {r : P → ℝ} (hr : ∀ x ∈ Kᶜ, SmoothScalarAt r x) :
    ContinuousOn (D.E r) Kᶜ :=
  D.cont_mass.continuousOn.mul
    ((continuousOn_const.mul (fun x hx => (hr x hx).continuousAt.continuousWithinAt)).rexp)

end Background
end Levi.CP2
