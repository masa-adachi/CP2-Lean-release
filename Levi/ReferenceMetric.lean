import Levi.ForcingBound
import Levi.BudgetVolume
import Levi.GlobalIntegrability
import Levi.RatioLimit

/-!
# From local expansions to the reference data of §§3–4

The four conclusions of this construction were separate fields in Initial.
Here the local data are required on the charts about points of K only.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Reference
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Q E : P → ℝ}
    {d : ℕ} {F : Form d}

theorem Expansion.local_integral (S : Expansion B K Q E x i) (h : Presents F B)
    (hk : B.atlas.Witness K) (hl : DiskLifting B K) (hi : x ∈ (B.e i).source) :
    ∃ W ∈ 𝓝 x, IntegrableOn S.total (W ∩ Kᶜ) fs :=
  combine_integrals (g := fun l y => (S.T l).budget (B.t i y))
    (fun l => (S.T l).local_budget h hk hl hi (S.src l))

theorem Expansion.ratio (S : Expansion B K Q E x i) (hk : B.atlas.Witness K)
    (hl : DiskLifting B K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => Q y / E y) (𝓝[Kᶜ] x) (𝓝 1) := by
  obtain ⟨_,hc⟩ := S.forcing_bound hk hx hi
  exact forcing_ratio_limit (half_pos S.pos) (S.growth hk hx hi)
    (offTrace_density_top hk hx hi) (S.lower hk hx hi) (S.total_small hk hl hx hi) hc

theorem along_set {α : Type*} {f : P → α} {l : Filter α}
    (ht : ∀ x ∈ K, Tendsto f (𝓝[Kᶜ] x) l) : Tendsto f (𝓝ˢ K ⊓ 𝓟 Kᶜ) l := by
  intro U hU
  exact eventually_inf_principal.mpr (eventually_nhdsSet_iff_forall.mpr
    (fun x hx => eventually_inf_principal.mp ((ht x hx).eventually hU)))

structure ReferenceData (B : Boxes P I) (K : Set P) where
  Q : P → ℝ
  E : P → ℝ
  smooth : ∀ x ∈ Kᶜ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ Q x
  continuous : ContinuousOn E Kᶜ
  nonneg : ∀ x ∈ Kᶜ, 0 ≤ E x
  expansion : ∀ x ∈ K, ∀ i, x ∈ (B.e i).source → Nonempty (Expansion B K Q E x i)

namespace ReferenceData
variable (S : ReferenceData B K)

theorem growth (hk : B.atlas.Witness K) : Tendsto S.E (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop := by
  apply along_set
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  obtain ⟨A⟩ := S.expansion x hx i hi
  exact A.growth hk hx hi

theorem ratio (hk : B.atlas.Witness K) (hl : DiskLifting B K) :
    Tendsto (fun x => S.Q x / S.E x) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1) := by
  apply along_set
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  obtain ⟨A⟩ := S.expansion x hx i hi
  exact A.ratio hk hl hx hi

theorem forcing (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K) :
    IntegrableOn (fun x => ((S.Q x - S.E x) / Real.sqrt (1 + S.E x))^2) Kᶜ fs := by
  refine integrable_forcing_of_local hk.compact.isClosed
    (fun x hx => (S.smooth x hx).continuousAt.continuousWithinAt) S.continuous S.nonneg ?_
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  obtain ⟨A⟩ := S.expansion x hx i hi
  obtain ⟨U,hU,hu⟩ := A.local_integral h hk hl hi
  obtain ⟨C,hC⟩ := A.forcing_bound hk hx hi
  let V := {y | y ∈ Kᶜ → ((S.Q y - S.E y) / Real.sqrt (1 + S.E y))^2 ≤ C * A.total y}
  have hV : V ∈ 𝓝 x := eventually_inf_principal.mp hC
  exact ⟨U ∩ V,inter_mem hU hV,fun y => C * A.total y,
    IntegrableOn.mono_set (hu.integrable.const_mul C) (fun _ hy => ⟨hy.1.1,hy.2⟩),
    fun _ hy => hy.1.2 hy.2⟩

theorem comparison (h : Presents F B) (hk : B.atlas.Witness K) :
    ∀ i, ∀ p ∈ B.atlas.trace K i, Nonempty (SourceBox B K S.E i p) := by
  rintro i _ ⟨x,⟨hi,hx⟩,rfl⟩
  obtain ⟨A⟩ := S.expansion x hx i hi
  exact h.sourceBox_of_local hk hi
    ⟨_,half_pos A.pos,eventually_inf_principal.mp (A.lower hk hx hi)⟩

def initial (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K) : Initial B K :=
  ⟨S.Q,S.E,S.smooth,S.continuous,S.nonneg,S.growth hk,S.ratio hk hl,
    S.forcing h hk hl,S.comparison h hk⟩

theorem source_mass (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K) :
    (∫⁻ x in Kᶜ, ENNReal.ofReal (S.Q x) ∂fs) = ⊤ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, -C ≤ S.Q x :=
  (S.initial h hk hl).source_mass hk

end ReferenceData
end Levi.CP2
