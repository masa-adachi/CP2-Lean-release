import Levi.BundleTrace
import Levi.BundleSign

/-!
# Vanishing trace and nonpositive density for the corrected metric

The correction equation uses the initial mass and the initial trace.
Adding the glued logarithm to its solution absorbs both initial terms
and gives a trace-free curvature defect on the complement of the trace.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {x : P} {v : Vec}

def correctedLog (h : Presents F B) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ)
    (u : P → ℝ) (x : P) := (background h).offset K j χ x + u x

theorem correctedLog_smooth (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hx : x ∈ Kᶜ) : SmoothScalarAt (correctedLog h K j χ u) x :=
  ((background h).smooth_offset h.smoothPull hk (disk_lifting hk) A x hx).add (hu.1 x hx)

theorem mass_correctedLog (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (u : P → ℝ) (x : P) :
    mass F x * Real.exp (2 * correctedLog h K j χ u x) =
      (initial h hk A).E x * Real.exp (2 * u x) := by
  rw [correctedLog,mul_add,Real.exp_add,← mul_assoc]
  rfl

theorem corrected_mass (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (u : P → ℝ) (hv : v ≠ 0) :
    weight v * (Real.exp (2 * potential (twist d) (correctedLog h K j χ u) v) * weight (F.A v)) =
      (initial h hk A).E (point v) * Real.exp (2 * u (point v)) := by
  rw [weighted_mass F _ hv,mass_correctedLog h hk A]

theorem trace_corrected (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    traceDef (defect F (potential (twist d) (correctedLog h K j χ u)) v) = 0 := by
  have hs := (background h).smooth_offset h.smoothPull hk (disk_lifting hk) A _ hx
  have hl : lap (correctedLog h K j χ u) (point v) - 4 * twist d =
      lap u (point v) + (initial h hk A).Q (point v) := by
    change lap (fun y => (background h).offset K j χ y + u y) (point v) - 4 * twist d =
      lap u (point v) + (-4 * twist d + lap ((background h).offset K j χ) (point v))
    rw [(background h).add _ _ _ hs (hu.1 _ hx)]
    ring
  apply mul_left_cancel₀ (weight_pos hv).ne'
  rw [trace_potential F hv (correctedLog_smooth h hk A hu hx),hl,
    mass_correctedLog h hk A,mul_zero]
  exact hu.2.2.1 _ hx

theorem density_nonpos (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hx : x ∈ Kᶜ) : density F (correctedLog h K j χ u) x ≤ 0 := by
  have hx' : point (liftP x) ∈ Kᶜ := by rwa [point_liftP]
  have hs := smooth_lift (liftP_ne x) (correctedLog_smooth h hk A hu hx')
  exact densityAt_nonpos ((model_smooth (twist d) (liftP_ne x)).add hs)
    (trace_corrected h hk A hu (liftP_ne x) hx')

end Levi.CP2.Bundle
