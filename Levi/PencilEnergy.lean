import Levi.PencilGreen
import Levi.PencilStokes

/-!
# The positive variation identity for all complementary domains

At a regular parameter the components of the cut fiber have separate
bounded coordinates. Each can have an arbitrary number of roots. The
data in this file belong to a germ in the base, so the roots and
components need no global labeling.
-/
noncomputable section
namespace Levi.ConePencil
open MeasureTheory Filter Topology

/-- A single domain in the cut fiber. The pole data for the Green formula
are calculated from the very same roots used in the variation formula. -/
structure CutDomain (z : ℂ) where
  count : ℕ
  roots : Fin count → MovingRoot
  simple : ∀ j, (roots j).Regular z
  smooth : ∀ j, ContDiffAt ℝ 1 (roots j).B z
  field : PuncturedGreen (fun j => (roots j).d z) (fun j => (roots j).c z)
  centers : ∀ j, field.center j = (roots j).s z

namespace CutDomain
variable {z : ℂ} (D : CutDomain z)

def B (t : ℂ) : ℂ := ∑ j, (D.roots j).B t

def energy : ℝ := ∫ w, D.field.density w

theorem energy_nonneg : 0 ≤ D.energy := integral_nonneg D.field.density_nonneg

theorem contDiff : ContDiffAt ℝ 1 D.B z :=
  ContDiffAt.sum fun j _ => D.smooth j

/-- Equations (8) and (9) on one component. -/
theorem derivative : dbar D.B z = ↑(4 / Real.pi * D.energy) := by
  unfold B
  rw [(moving_sum D.roots D.simple).2, energy,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, D.field.energy_identity]
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

end CutDomain

/-- A regular germ of the base coefficient given by (7). -/
structure Chamber (B : ℂ → ℂ) (z : ℂ) where
  count : ℕ
  domains : Fin count → CutDomain z
  formula : B =ᶠ[𝓝 z] fun t => ∑ i, (domains i).B t

namespace Chamber
variable {B : ℂ → ℂ} {z : ℂ} (H : Chamber B z)

/-- Formula (9), summed over both sides of the hypersurface. -/
theorem equation_9 :
    dbar B z = ↑(4 / Real.pi * ∑ i, (H.domains i).energy) := by
  rw [dbar_congr H.formula, dbar_sum (fun i => (H.domains i).B)
    (fun i => (H.domains i).contDiff.differentiableAt le_rfl), Finset.mul_sum,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (H.domains i).derivative

include H in
theorem positive : PositiveAt B z := by
  refine ⟨ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun i _ =>
    (H.domains i).contDiff) H.formula, ?_⟩
  rw [H.equation_9, Complex.ofReal_re]
  exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
    (Finset.sum_nonneg fun i _ => (H.domains i).energy_nonneg)

end Chamber
end Levi.ConePencil
