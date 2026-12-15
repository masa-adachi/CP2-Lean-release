import Levi.PencilHarmonicDisk
import Levi.PencilPerron

/-!
# Existence of the reduced logarithm in Section 2

Combine harmonic extension on disks, the Perron argument, and the
barriers provided by regular height levels. This removes the Dirichlet
and compactness assumptions from the exhaustion argument.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology
open scoped ContDiff

variable {D : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ}

/-- Boundary barriers suffice for solving the ordinary harmonic problem. -/
theorem PlanarPoisson.HasBarriers.dirichlet (h : PlanarPoisson.HasBarriers D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) : PlanarPoisson.HarmonicDirichlet D :=
  PlanarPoisson.perron ho hb (fun {_ _} hr {_} hg => harmonic_disk hr hg) h

/-- Existence, the uniform collar estimate, and uniqueness from the
geometric collar data and smoothness of the coefficient. -/
theorem ConeCollar.solve_unconditional (C : ConeCollar D P g) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D, |H z - g z| ≤ b * C.y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D := by
  obtain ⟨ε,hε,hzero,hbarr⟩ := C.regular_exhaustion ho hb
  apply C.solve_of_harmonic ho hb hp ε hε hzero
  exact fun n => (hbarr n).dirichlet (C.open_truncate ho _) (hb.subset fun _ hz => hz.1)

end Levi.ConePencil
