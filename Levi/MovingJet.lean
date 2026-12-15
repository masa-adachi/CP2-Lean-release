import Levi.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The moving transverse coefficients of §7

At fixed plaque coordinate the real parameter is t, the graph height is
f(t), and u(t) is the slope. The coefficients are defined by (7.2).
Smoothness and nonvanishing of the transverse derivative imply the
transport law used for the finite Taylor identity (7.9).
-/
noncomputable section
namespace Levi.Jets

open Set Filter Topology
open scoped ContDiff

/-- The iterates of the operator D = (∂ₜ f)⁻¹ ∂ₜ. -/
def transverseDeriv (f u : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => u
  | n+1 => fun t => (deriv f t)⁻¹ * deriv (transverseDeriv f u n) t

def movingJet (f u : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  transverseDeriv f u n t / n.factorial

theorem movingJet_zero (f u : ℝ → ℂ) (t : ℝ) : movingJet f u 0 t = u t := by
  simp [movingJet,transverseDeriv]

variable {s : Set ℝ} {f u : ℝ → ℂ}

theorem transverseDeriv_smooth (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (transverseDeriv f u n) s := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact ((hf.deriv_of_isOpen hs (m := ∞) le_rfl).inv hn).mul
      (ih.deriv_of_isOpen hs (m := ∞) le_rfl)

theorem movingJet_smooth (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (movingJet f u n) s :=
  (transverseDeriv_smooth hs hf hu hn n).div_const _

theorem movingJet_transport (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0) :
    Transport s f (deriv f) (movingJet f u) := by
  intro t ht
  refine ⟨((hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt, ?_⟩
  intro n
  have h := ((transverseDeriv_smooth hs hf hu hn n).contDiffAt
    (hs.mem_nhds ht)).differentiableAt (by simp)
  change HasDerivAt (fun y => transverseDeriv f u n y / (n.factorial : ℂ)) _ t
  convert h.hasDerivAt.div_const (n.factorial : ℂ) using 1
  have ht' := hn t ht
  have hn' : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs' : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  unfold movingJet
  rw [transverseDeriv,Nat.factorial_succ,Nat.cast_mul]
  rw [Nat.cast_add,Nat.cast_one] at hs'
  field_simp
  ring

theorem movingJet_identify (hs : IsOpen s) (hconv : Convex ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) {r q V C : ℝ}
    (hr : 0 < r) (hq : 0 ≤ q) (hq' : q < 1) (hV : ∀ t ∈ s, ‖deriv f t‖ ≤ V)
    (hb : ∀ t ∈ s, ∀ n, ‖movingJet f u n t‖ * r ^ n ≤ C)
    (hd : ∀ t ∈ s, ‖f y - f t‖ ≤ r * q) :
    HasSum (fun j => movingJet f u j x * (f y - f x) ^ j) (u y) := by
  simpa only [movingJet_zero] using
    (movingJet_transport hs hf hu hn).identify hconv hx hy hr hq hq' hV hb hd

end Levi.Jets
