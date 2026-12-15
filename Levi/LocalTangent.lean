import Levi.ProjectiveClosure
import Levi.LineGerm

/-!
# Local projective directions and invariant compact sets

Use only germs of nonconstant analytic discs. A direction is represented
by a point of the dual plane, and pairing with it is complex bilinear.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology

/-- Through each point there is a nonconstant analytic disc germ in the
set, annihilated by the covector field along the disc. -/
def TangentDiscs (K : Set P) (L : P → P) : Prop :=
  ∀ p ∈ K, ∃ u : ℂ → Vec, u 0 ≠ 0 ∧ point (u 0) = p ∧ AnalyticAt ℂ u 0 ∧
    (¬ ∀ᶠ z in 𝓝 (0:ℂ), point (u z) = p) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), u z ≠ 0 ∧ point (u z) ∈ K ∧
      ∀ v : Vec, v ≠ 0 → point v = L (point (u z)) → ∑ i, v i * deriv u z i = 0

theorem TangentDiscs.discs {K : Set P} {L : P → P} (h : TangentDiscs K L) :
    HasDiscs K := by
  intro p hp
  obtain ⟨u,hu,hp',ha,hn,he⟩ := h p hp
  refine ⟨u,hu,(point_eq hu).symm.trans hp',ha,?_,?_⟩
  · filter_upwards [he] with z hz
    exact ⟨hz.1, by rw [← point_eq hz.1]; exact hz.2.1⟩
  · intro h'
    apply hn
    filter_upwards [h'] with z hz
    obtain ⟨h₀,h₁⟩ := hz
    exact (point_eq h₀).trans h₁

end Levi.CP2
