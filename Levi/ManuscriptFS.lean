import Levi.PlaqueCompact
import Levi.EtaEnergy
import Levi.FSCorrection
import Levi.FSDivergence
import Levi.GreenDirichlet
import Levi.GreenTransfer
import Levi.ConeJets

/-!
# From a missed singular locus through the analytic estimates in §6

The projective background, elliptic correction, divergence presentation,
and plaque estimates are constructed from the foliation and the witness.
The last section isolates the outstanding differential form construction.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u a b : P → ℝ} {k : ℝ}

namespace ConeMetric

def plaques (h : Presents F B) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ)
    (u : P → ℝ) (i : I) := (background h).plaqueQ K j χ i u

theorem lemma_3_3 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    let S := initial h hk A
    Tendsto S.E (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
    Tendsto (fun y => S.Q y / S.E y) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1) ∧
    IntegrableOn (fun y => ((S.Q y - S.E y) / Real.sqrt (1 + S.E y)) ^ 2) Kᶜ fs :=
  (background h).lemma_3_3 h hk (disk_lifting hk) A

theorem lemma_4_1 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    let S := initial h hk A
    (∫⁻ x in Kᶜ, ENNReal.ofReal (S.Q x) ∂fs) = ⊤ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, -C ≤ S.Q x :=
  (initial h hk A).source_mass hk

theorem proposition_5_2 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap grad u) : BoxEnergy B K (plaques h K j χ u) :=
  (background h).local_energies h hk A hu gradient (divergence h)

open Levi.Transverse.Plaque in
/-- Both estimates on every compact part of a flow box, in particular on
the closure of any smaller product box. -/
theorem compact_5_2 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap grad u) (i : I) {V : Set PlanePair}
    (hc : IsCompact V) (ht : V ⊆ (B.e i).target) :
    FirstEnergy (offTrace B K i) V (plaques h K j χ u i) ∧
    ∀ v : PlanePair, v.2 = 0 → SecondEnergy (offTrace B K i) V (plaques h K j χ u i) v :=
  (proposition_5_2 h hk A hu).compact hk i
    ((background h).smooth_plaque h hk (disk_lifting hk) A hu Subset.rfl) hc ht

/-- The same correction has both the global and all the local estimates. -/
theorem corrected_energies (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) :
    ∃ u, Corrected (initial h hk A) lap grad u ∧ BoxEnergy B K (plaques h K j χ u) := by
  obtain ⟨u,hu⟩ := proposition_4_2 h hk A
  exact ⟨u,hu,proposition_5_2 h hk A hu⟩

/-- The remaining input for the norm estimate is the local lift comparison. -/
theorem equation_6_6 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap grad u)
    (ha : ContinuousOn a Kᶜ) (hb : ContinuousOn b Kᶜ)
    (hs : LiftBounds B K (plaques h K j χ u) a b) :
    Integrable (fun y : Domain K =>
      (1 + (initial h hk A).E y.val) * a y.val ^ 2 + b y.val ^ 2) (vol K) := by
  have hi := ((background h).cost_bound h hk A hu ha hb hs).integrable h hk
    (proposition_5_2 h hk A hu)
  refine hi.congr (Eventually.of_forall fun y => ?_)
  change (initial h hk A).pairCost a b y.val = _
  rw [Initial.pairCost,mul_pow,(initial h hk A).root_sq]

theorem realized (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap grad u)
    (hf : Manuscript.FormInput (initial h hk A) lap u k
      (plaques h K j χ u) ((background h).tests h hk A)) :
    Manuscript.Realized (initial h hk A) lap u k := by
  obtain ⟨R,W,rR,aR,rW,aW,T,hs,hcut⟩ := hf
  have hi : T.FinitePair :=
    ((background h).cost_bound h hk A hu T.contA T.contB hs).integrable h hk
      (proposition_5_2 h hk A hu)
  obtain ⟨r⟩ := hcut hi
  exact ⟨R,W,rR,aR,rW,aW,_,T.matches_metric hi ((background h).tests h hk A) r⟩

/-- The as-yet unproved part of §6 for a fixed finite partition. -/
def FormsFor (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (k : ℝ) : Prop :=
  ∀ u, Corrected (initial h hk A) lap grad u →
    Manuscript.FormInput (initial h hk A) lap u k
      (plaques h K j χ u) ((background h).tests h hk A)

theorem proposition_2_2 (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hf : FormsFor h hk A k) : k^2 ≤ 0 := by
  obtain ⟨u,hu⟩ := proposition_4_2 h hk A
  obtain ⟨R,W,rR,aR,rW,aW,T,ht⟩ := realized h hk A hu (hf u hu)
  exact Manuscript.normal_square hk.compact hu ht

end ConeMetric

open ConeMetric

/-- The entire analytic construction from a hypothetical regular leaf.
There is no extra geometric, PDE or differential-form hypothesis here. -/
theorem Presents.fs_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), ∃ hk : B.atlas.Witness K,
    ∃ (n : ℕ) (j : Fin n → I) (χ : Fin n → P → ℝ) (A : BoxPartition B K j χ),
      let S := ConeMetric.initial h hk A
      (∫⁻ x in Kᶜ, ENNReal.ofReal (S.Q x) ∂fs) = ⊤ ∧
      Nonempty (MetricCutoffs K S.rootWeight) ∧
      ∃ u, Corrected S lap ConeMetric.grad u ∧ BoxEnergy B K (plaques h K j χ u) := by
  obtain ⟨K,hsub,hk⟩ := h.witness_of_leaf hp miss
  obtain ⟨n,j,χ,A⟩ := exists_boxPartition hk
  exact ⟨K,hsub,hk,n,j,χ,A,(ConeMetric.lemma_4_1 h hk A).1,
    (background h).metric_cutoffs h hk A,corrected_energies h hk A⟩

namespace Manuscript

/-- The only construction still requested in the reduction to Theorem A.
It need only be supplied for one partition of each remaining obstruction. -/
def SectionSix : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → ∀ h : Presents F B,
    ∀ K, ∀ e : ObstructionClass F B K,
    ∃ (n : ℕ) (j : Fin n → I) (χ : Fin n → P → ℝ) (A : BoxPartition B K j χ),
      FormsFor h e.1.witness A ((d : ℝ)+2)

theorem minimal_of_section_six (s : SectionSix) : MinimalSetConjecture := by
  apply minimal_iff_restricted.mpr
  intro d I F B hr h K e
  obtain ⟨_,_,_,A,H⟩ := s F B hr h K e
  exact (not_lt_of_ge (ConeMetric.proposition_2_2 h e.1.witness A H)) (by positivity)

/-- The converse uses the absence of obstructions and is vacuous. -/
theorem section_six_iff_minimal : SectionSix ↔ MinimalSetConjecture :=
  ⟨minimal_of_section_six,fun h _ _ F B hr hp K e => False.elim (h F B hr hp K e.1.exceptional)⟩

theorem theoremA_of_section_six (s : SectionSix) (F : Form d) (B : Boxes P I)
    (hr : F.Reduced) (h : Presents F B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  minimal_iff_closures.mp (minimal_of_section_six s) F B hr h p hp

theorem theoremB_of_section_six (s : SectionSix) (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  smooth_of_germs (minimal_of_section_six s) ct mer flow

end Manuscript
end Levi.CP2
