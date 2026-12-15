import Levi.PencilRealBoxes

/-!
# Invariance tested only on the regular locus

For each central plaque, translate the parameter on its holomorphic
lift. At a singular value the one-form already vanishes. Elsewhere the
pointwise test on the translated disc proves the required tangency.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P}

/-- On the regular locus the form annihilates the velocity of every
holomorphic disc germ lying in the hypersurface. -/
def RegularTangency (F : Form d) (M : Set P) : Prop :=
  ∀ v : Vec, v ≠ 0 → point v ∈ M → F.A v ≠ 0 → ∀ γ : ℂ → Vec,
    γ 0 = v → AnalyticAt ℂ γ 0 → (∀ᶠ z in 𝓝 (0:ℂ), point (γ z) ∈ M) →
      pairing F v (deriv γ 0) = 0

theorem RegularTangency.tangent (ht : RegularTangency F M) (hs : SmoothLeviFlat M) :
    F.Tangent M := by
  intro p hp
  obtain ⟨A⟩ := hs.patches p hp
  obtain ⟨u,hu,he⟩ := A.lift_slice
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), point (u z) ∈ M := by
    filter_upwards [he,A.in_set] with z h h'
    obtain ⟨hn,hq⟩ := h
    rwa [point_eq hn,hq]
  refine ⟨A,u,hu,?_⟩
  filter_upwards [he,hm.eventually_nhds,hu.eventually_analyticAt] with z hz hm hu
  obtain ⟨hn,hq⟩ := hz
  refine ⟨hn,hq,?_⟩
  by_cases h : F.A (u z) = 0
  · simp [h]
  let f (w : ℂ) := w + z
  have hf : HasDerivAt f 1 0 := (hasDerivAt_id' (0:ℂ)).add_const z
  have h₀ : f 0 = z := zero_add _
  have hu' : AnalyticAt ℂ u (f 0) := by rwa [h₀]
  have hf' : AnalyticAt ℂ f 0 := analyticAt_id.add analyticAt_const
  have hl : Tendsto f (𝓝 0) (𝓝 z) := h₀ ▸ hf.continuousAt.tendsto
  have ht' := ht (u z) hn hm.self_of_nhds h (u ∘ f) (congrArg u h₀) (hu'.comp hf')
    (hl.eventually hm)
  rw [(hu'.differentiableAt.hasDerivAt.scomp 0 hf).deriv,h₀,one_smul] at ht'
  exact ht'

end Levi.ConePencil
