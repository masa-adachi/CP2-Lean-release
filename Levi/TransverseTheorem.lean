import Levi.Uniformization
import Levi.ManuscriptGluing

/-!
# The actual transverse domains in the manuscript

All lifting, gradient, curvature and integration inputs in Lemma 3.2
are now internal. The remaining metric in Lemma 3.3 is the background
on the projective plane before the deleted set is specified.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Reference
open scoped ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I}
    {d : ℕ} {F : Form d} {Δ : Operator}

theorem disk_lifting (hk : B.atlas.Witness K) : DiskLifting B K :=
  fun i _ hz => uniformizedAt_of_subset_disk (transverse_open_of_witness hk i) (fun _ h => h.1) hz

theorem curvature_3_2 (hk : B.atlas.Witness K) {z : ℂ} (hz : z ∈ offTrace B K i) :
    0 < diskDensity (offTrace B K i) z ∧
    ContDiffAt ℝ ∞ (fun t => Real.log (diskDensity (offTrace B K i) t)) z ∧
    planarLap (fun t => Real.log (diskDensity (offTrace B K i) t)) z =
      diskDensity (offTrace B K i) z ^ 2 := by
  exact (disk_lifting hk i z hz).log_density

theorem lemma_3_2 (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source) :
    ∃ A : Transition B K i j x,
      Tendsto (fun y => A.logRatio (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) ∧
      Tendsto (fun y => ‖fderiv ℝ A.logRatio (B.t i y)‖ / boxDensity B K i y)
        (𝓝[Kᶜ] x) (𝓝 0) ∧
      ∀ V : Set ℂ, IsCompact V → V ⊆ A.common →
        IntegrableOn A.budget (V ∩ offTrace B K i) volume := by
  obtain ⟨A⟩ := transition_exists hk.saturated hi hj
  exact ⟨A,A.estimates hk (disk_lifting hk) hx hi hj⟩

/-- One finite partition works for every smooth background in this statement. -/
theorem Presents.glued_reference (h : Presents F B) (hk : B.atlas.Witness K) :
    ∃ (n : ℕ) (l : Fin n → I) (χ : Fin n → P → ℝ), BoxPartition B K l χ ∧
      ∀ (Δ : Operator) (D : Background B Δ),
        let r := D.offset K l χ
        Tendsto (D.E r) (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
        Tendsto (fun y => D.Q r y / D.E r y) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1) ∧
        IntegrableOn (fun y => ((D.Q r y - D.E r y) / Real.sqrt (1 + D.E r y)) ^ 2) Kᶜ fs ∧
        (∫⁻ y in Kᶜ, ENNReal.ofReal (D.Q r y) ∂fs) = ⊤ ∧
        ∃ C > 0, ∀ y ∈ Kᶜ, -C ≤ D.Q r y := by
  obtain ⟨n,l,χ,A⟩ := exists_boxPartition hk
  refine ⟨n,l,χ,A,?_⟩
  intro Δ D
  obtain ⟨he,hq,hf⟩ := D.lemma_3_3 h hk (disk_lifting hk) A
  exact ⟨he,hq,hf,D.lemma_4_1 h hk (disk_lifting hk) A⟩

end Levi.CP2
