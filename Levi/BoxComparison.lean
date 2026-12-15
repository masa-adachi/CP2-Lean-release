import Levi.IntersectionGradient
import Levi.PlaneEnergy
import Levi.TransverseChanges
import Levi.DiskCurvature

/-!
# Local comparisons on a pair of genuine flow boxes

The lifting hypothesis concerns only the original planar domains. The local
energy is derived from a curvature equation on the plane, including the
terms that meet the deleted set.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse
open scoped ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I}

def DiskLifting (B : Boxes P I) (K : Set P) : Prop :=
  ∀ i, ∀ z ∈ offTrace B K i, UniformizedAt (offTrace B K i) z

theorem box_center (hi : x ∈ (B.e i).source) :
    B.t i x ∈ ball (0:ℂ) 1 := by
  have h := (B.e i).map_source hi
  rw [B.target] at h
  exact h.2

namespace Transition
variable (A : Transition B K i j x)

def common := (A.U ∩ A.G ⁻¹' ball (0:ℂ) 1) ∩ ball (0:ℂ) 1

theorem common_open : IsOpen A.common :=
  (A.hol.continuousOn.isOpen_inter_preimage A.openU isOpen_ball).inter isOpen_ball

theorem center_mem (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    B.t i x ∈ A.common := by
  refine ⟨⟨A.atU,?_⟩,box_center hi⟩
  change A.G (B.t i x) ∈ ball (0:ℂ) 1
  rw [← A.coord.self_of_nhds]
  exact box_center hj

theorem log_zero (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    Tendsto (fun y => A.logRatio (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) :=
  (A.log_limit hk A.atU (box_center hi) (fun h => ((offTrace_iff hk.saturated hi).mp h) hx)
    (A.center_mem hi hj).1.2).comp (offTrace_tendsto hk.saturated hi)

theorem equation (hl : DiskLifting B K) {z : ℂ} (hz : z ∈ A.common ∩ offTrace B K i) :
    ContDiffAt ℝ ∞ A.logRatio z ∧
    planarLap A.logRatio z = diskDensity (offTrace B K i) z ^ 2 * reaction (A.logRatio z) :=
  disk_overlap_equation (hl _ _ hz.2) (hl _ _ ((A.compat _ hz.1.1.1).mpr hz.2))
    (A.hol _ hz.1.1.1) (A.nonzero _ hz.1.1.1) rfl

def budget (z : ℂ) :=
  ‖fderiv ℝ A.logRatio z‖ ^ 2 + (diskDensity (offTrace B K i) z * A.logRatio z) ^ 2

theorem budget_nonneg (z : ℂ) : 0 ≤ A.budget z := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- (3.3) for the logarithmic ratio on the smaller overlap. -/
theorem energy (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    {V : Set ℂ} (hc : IsCompact V) (hs : V ⊆ A.common) :
    IntegrableOn A.budget (V ∩ offTrace B K i) volume := by
  apply plane_energy A.common_open (transverse_open_of_witness hk i) hc hs
  · exact fun z hz => ((A.equation hl hz).1.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  · exact fun z hz => (hl _ _ hz.2).smooth_density.continuousAt.continuousWithinAt
  · exact fun z hz => (A.equation hl hz).2
  · exact fun z hz => A.log_limit hk hz.1.1.1 hz.1.2 hz.2 hz.1.1.2

/-- Integrating in the plaque variable requires only finite area. -/
theorem energy_prod (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    {V D : Set ℂ} (hc : IsCompact V) (hs : V ⊆ A.common) (hd : IsCompact D) :
    IntegrableOn (fun w : ℂ × ℂ => A.budget w.2) (D ×ˢ (V ∩ offTrace B K i)) volume := by
  have hi : Integrable (fun _ : ℂ => (1 : ℝ)) (volume.restrict D) :=
    integrableOn_const.mpr (Or.inr hd.measure_lt_top)
  have hp := hi.mul_prod (A.energy hk hl hc hs).integrable
  simpa only [one_mul,Measure.prod_restrict,IntegrableOn,Measure.volume_eq_prod] using hp

theorem gradient_zero (hk : B.atlas.Witness K) (hl : DiskLifting B K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    Tendsto (fun y => ‖fderiv ℝ A.logRatio (B.t i y)‖ / diskDensity (offTrace B K i) (B.t i y))
      (𝓝[Kᶜ] x) (𝓝 0) := by
  have h₁ : B.t i x ∈ B.atlas.trace K i := ⟨x,⟨hi,hx⟩,rfl⟩
  have h₂ : A.G (B.t i x) ∈ B.atlas.trace K j := by
    rw [← A.coord.self_of_nhds]
    exact ⟨x,⟨hj,hx⟩,rfl⟩
  have hg := disk_overlap_gradient_of_lifts (h := A.logRatio) (G := A.G) (H := A.H)
    (transverse_open_of_witness hk i) (fun h => h.2 h₁) (offTrace_bounded h₁)
    (transverse_open_of_witness hk j) (fun h => h.2 h₂) (offTrace_bounded h₂)
    (A.openU.mem_nhds A.atU) A.openU (A.openV.mem_nhds (A.maps A.atU))
    (A.hol _ A.atU).continuousAt
    (fun w hw => (A.hol w hw.2).differentiableAt.differentiableWithinAt) A.to_target
    (fun w hw => (A.invhol w hw.2).differentiableAt.differentiableWithinAt) A.to_source
    (fun _ h => A.left h.2) (hl j) (hl i) rfl
  exact hg.comp (offTrace_tendsto hk.saturated hi)

/-- Lemma 3.2 on flow boxes. There are no PDE, integration-by-parts
or derivative bounds among the hypotheses. -/
theorem estimates (hk : B.atlas.Witness K) (hl : DiskLifting B K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    Tendsto (fun y => A.logRatio (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) ∧
    Tendsto (fun y => ‖fderiv ℝ A.logRatio (B.t i y)‖ / diskDensity (offTrace B K i) (B.t i y))
      (𝓝[Kᶜ] x) (𝓝 0) ∧
    ∀ V : Set ℂ, IsCompact V → V ⊆ A.common →
      IntegrableOn A.budget (V ∩ offTrace B K i) volume :=
  ⟨A.log_zero hk hx hi hj,A.gradient_zero hk hl hx hi hj,fun _ => A.energy hk hl⟩

end Transition
end Levi.CP2
