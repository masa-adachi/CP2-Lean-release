import Levi.ProjectiveCutoffs
import Levi.ManuscriptGluing

/-!
# Passing from ambient Lipschitz cutoffs to §6

The scalar cutoffs, their convergence, and their local slopes come from
the projective distance construction. The remaining assumptions identify
the geometric germs and supply chart partitions of the two primitives.
The norm comparison is local in the ambient distance. The partitions
allow locally Lipschitz fields and use derivative identities almost
everywhere, as in LocalStokes.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.Complement Levi.Combined Levi.Reference
open scoped NNReal

structure CutRealization {K : Set P} {R W : Type*}
    [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]
    (k : ℝ) (data : Weighted (vol K) R W) {m : P → ℝ} (c : MetricCutoffs K m) where
  ref : P → ℝ
  vanish : ∀ x ∈ K, ref x = 0
  reference : LocalStokes.Partition fs (fun x => ref x - 2 * (2*k)^2)
  agree : ∀ y, (data.frame y).ref = ref y.val
  cutoff : ∀ n y, (data.frame y).Cut (c.cut n y.val)
  L : ℝ
  nonneg : 0 ≤ L
  comparison : ∀ n y (A : ℝ≥0) (U : Set P), U ∈ 𝓝 y.val →
    LipschitzOnWith A (c.cut n) U →
      ‖(data.frame y).ev ((data.frame y).D.d (cutoff n y).χ)‖ ≤ L * (A : ℝ)
  primitive : ∀ n, LocalStokes.Partition (vol K) (fun y => (cutoff n y).exactCoeff)

namespace CutRealization

variable {K : Set P} {R W : Type*}
    [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]
    {k : ℝ} {data : Weighted (vol K) R W} {m : P → ℝ} {c : MetricCutoffs K m}
    (r : CutRealization k data c) (hm : ∀ y, data.m y = m y.val)

include hm in
theorem derivative (n : ℕ) (y : Domain K) :
    ‖(data.frame y).ev ((data.frame y).D.d (r.cutoff n y).χ)‖ ≤
      (r.L * c.t n) * data.m y := by
  obtain ⟨A,hA,U,hU,hl⟩ := c.control n y.val y.property
  rw [hm,mul_assoc]
  exact (r.comparison n y A U hU hl).trans (mul_le_mul_of_nonneg_left hA r.nonneg)

/-- Attach the prescribed scalar cutoffs to the very same weighted data.
The resulting decay rate is the original rate times a fixed constant. -/
def toMetricData (r : CutRealization k data c) (hm : ∀ y, data.m y = m y.val) :
    MetricData K k R W where
  data := data
  ref := r.ref
  vanish := r.vanish
  reference := r.reference
  agree := r.agree
  χ n y := c.cut n y.val
  cutoff := r.cutoff
  meas n := ((c.lip n).continuous.comp continuous_subtype_val).aestronglyMeasurable
  range n y := c.range n y.val
  limit y := c.limit y.val y.property
  t n := r.L * c.t n
  tpos n := mul_nonneg r.nonneg (c.nonneg n)
  rate := by simpa only [mul_zero] using c.small.const_mul r.L
  derivative := r.derivative hm
  primitive := r.primitive

@[simp] theorem toMetricData_data : (r.toMetricData hm).data = data := rfl

end CutRealization
end Levi.CP2
