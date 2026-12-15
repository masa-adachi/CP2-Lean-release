import Levi.ProjectiveFoliation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The homogeneous Jouanolou field and its angular coordinates
Sector and Lyapunov ideas follow Corrêa–Reis, arXiv:2611.12402.
We will use only local tangent curves and compact extremizers.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology
abbrev Tri := Fin 3 → ℝ
def hi (θ : Tri) := max (max (θ 0) (θ 1)) (θ 2)
def lo (θ : Tri) := min (min (θ 0) (θ 1)) (θ 2)
def mid (θ : Tri) := θ 0 + θ 1 + θ 2 - hi θ - lo θ
def spread (θ : Tri) := hi θ - lo θ
def beta (d : ℕ) (θ : Tri) (i : Fin 3) :=
  (d:ℝ) * (θ (i+1) - mid θ) - (θ i - mid θ)
def polar (r θ : ℝ) := (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)
def vec (r θ : Tri) : Vec := fun i => polar (r i) (θ i)
def J (d : ℕ) (v : Vec) : Vec := fun i => v (i+1)^d

/-- Properties of a cone over a compact regular saturated set, with the origin added. -/
structure Trapped (d : ℕ) (S : Set Vec) : Prop where
  closed : IsClosed S
  scale : ∀ {v}, v ∈ S → ∀ c : ℂ, c • v ∈ S
  regular : ∀ {v}, v ∈ S → v ≠ 0 → ∀ c : ℂ, J d v ≠ c • v
  arc : ∀ {v}, v ∈ S → v ≠ 0 → ∀ a : ℂ, ∃ u : ℂ → Vec, u 0 = v ∧
    HasDerivAt u (a • J d v) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), u t ∈ S

theorem polar_mul (r θ s φ : ℝ) : polar r θ * polar s φ = polar (r*s) (θ+φ) := by
  simp only [polar, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem polar_pow (r θ : ℝ) (n : ℕ) : polar r θ ^ n = polar (r^n) (n * θ) := by
  simp only [polar, mul_pow, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, Complex.exp_nat_mul]

theorem polar_ne {r : ℝ} (h : 0 < r) (θ : ℝ) : polar r θ ≠ 0 :=
  mul_ne_zero (by exact_mod_cast h.ne') (Complex.exp_ne_zero _)

theorem continuous_polar : Continuous fun x : ℝ × ℝ => polar x.1 x.2 := by
  unfold polar
  fun_prop

end Levi.CP2.Jouanolou
