import Levi.InteriorExhaustion

/-!
# Maximum principle for the shifted comparison step

The input is the pointwise second-order inequality at a local maximum.
A positive zeroth-order term upgrades this to the comparison on a domain
with zero Dirichlet data, including a domain with several components.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology Set MeasureTheory Levi.FlowBox Levi.Complement Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold

variable {u v : P → ℝ} {U : Set P} {k : ℝ} {Δ : Operator}

def DirRegular (U : Set P) (u : P → ℝ) :=
  Continuous u ∧ ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u x

def AtMax (Δ : Operator) : Prop :=
  ∀ u v x, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u x →
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ v x →
    IsLocalMax (fun z => u z - v z) x → Δ u x ≤ Δ v x

theorem AtMax.compare (h : AtMax Δ) (hk : 0 < k)
    (hu : DirRegular U u) (hv : DirRegular U v) (he : ∀ x ∉ U, u x ≤ v x)
    (hi : ∀ x ∈ U, -Δ u x + k * u x ≤ -Δ v x + k * v x) :
    u ≤ v := by
  intro x
  by_contra! hn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set P).Nonempty from ⟨x,mem_univ x⟩)
    (hu.1.sub hv.1).continuousOn
  have hp : 0 < u y - v y := (sub_pos.mpr hn).trans_le (hy (mem_univ x))
  have hyU : y ∈ U := by_contra fun ha => (not_lt_of_ge (he y ha)) (sub_pos.mp hp)
  have hh := h u v y (hu.2 y hyU) (hv.2 y hyU)
    (hy.isLocalMax (univ_mem : univ ∈ 𝓝 y))
  exact False.elim (by linarith only [mul_pos hk hp,hi y hyU,hh])

end Levi.CP2
