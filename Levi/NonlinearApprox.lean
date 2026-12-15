import Levi.ShiftStability
import Levi.ShiftApprox

/-!
# Uniform approximation for a nonlinear shifted projective equation

For a reaction whose scalar Lipschitz constant is strictly below the
shift, the projective polynomial approximation theorem supplies every
linear update needed in the residual argument.
-/

namespace Levi.CP2.ConeMetric

theorem nonlinear_approx {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hrk : r < k)
    (H : P → ℝ → ℝ) (hc : ∀ u : P → ℝ, Continuous u → Continuous (fun x => H x (u x)))
    (hl : ∀ x a b, |H x a - H x b| ≤ r * |a - b|) {ε : ℝ} (he : 0 < ε) :
    ∃ ψ : P → ℝ, (∀ x, SmoothScalarAt ψ x) ∧
      ∀ x, |-lap ψ x + k * ψ x - H x (ψ x)| < ε :=
  nonlinear_of_shift hk hr hrk (fun h hh _ hδ => shifted_approx hk h hh hδ) hc hl he

end Levi.CP2.ConeMetric
