import Levi.PencilProjective
import Levi.PencilTrace
import Levi.PencilBoundary

/-!
# Hyperbolic cone metrics on a pencil of projective lines

The obstruction below applies to a family with the specified local
geometric and analytic data. Constructing such a family from a hypothetical
invariant hypersurface is a separate task. In particular no theorem on the
nonexistence of compact saturated sets is used to manufacture these data.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

/-- Local decomposition of (7) near a critical value. The two lists are
independent. Either may be empty. The equality is only on regular fibers. -/
structure CriticalFiber (B : ℂ → ℂ) (K : Set ℂ) (z : ℂ) where
  interiors : ℕ
  contacts : ℕ
  cluster : Fin interiors → ClusterData K z
  contact : Fin contacts → ContactData K z
  assemble : ∀ᶠ t in 𝓝[Kᶜ] z, B t =
    (∑ i, (cluster i).B t) + ∑ j, (contact j).B t

theorem CriticalFiber.has_limit {B : ℂ → ℂ} {K : Set ℂ} {z : ℂ}
    (D : CriticalFiber B K z) : ∃ b, Tendsto B (𝓝[Kᶜ] z) (𝓝 b) := by
  choose b hb using fun i => (D.cluster i).has_limit
  choose c hc using fun j => (D.contact j).has_limit
  have h₁ := tendsto_finset_sum Finset.univ (fun i _ => hb i)
  have h₂ := tendsto_finset_sum Finset.univ (fun j _ => hc j)
  exact ⟨_, (h₁.add h₂).congr' (D.assemble.mono fun _ h => h.symm)⟩

/-- The geometric input after normalization of the center and choice of
affine base coordinate. The local descriptions must give the same B.
No global derivative sign, limit on the critical set, or residue is a field. -/
structure ConeFamily {d : ℕ} (F : Form d) where
  B : ℂ → ℂ
  center : CenterData F B
  isolated : Set ℂ
  finite : isolated.Finite
  arcs : ℕ
  γ : Fin arcs → ℝ → ℂ
  smooth : ∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)
  regular : ∀ z ∉ criticalSet isolated γ, Nonempty (RegularFiber B z)
  critical : ∀ z ∈ criticalSet isolated γ,
    Nonempty (CriticalFiber B (criticalSet isolated γ) z)

/-- The energy and the exceptional residue are incompatible in every
degree, including degree three. -/
theorem no_cone_pencil {d : ℕ} (F : Form d) : IsEmpty (ConeFamily F) := by
  constructor
  intro D
  exact projective_obstruction D.center D.finite D.smooth D.regular fun z hz =>
    (D.critical z hz).elim fun H => H.has_limit

end Levi.ConePencil
