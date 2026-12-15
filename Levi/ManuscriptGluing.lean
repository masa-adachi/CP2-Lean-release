import Levi.Gluing
import Levi.ModelEnergy
import Levi.ContactReduction

/-!
# The reference metric in the two reductions

The hypotheses of Lemmas 3.3 and 4.1 below concern only the original
flow boxes, lifting on their transverse domains, and the smooth background.
Neither lemma is itself a proof of either nonexistence statement.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference Levi.Dirichlet
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {Δ : Operator}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d}

namespace Background
variable (D : Background B Δ)

/-- Error in the adapted frame over a base box. -/
def localError (D : Background B Δ) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ)
    (i : I) : P → ℝ := D.errorLog K i (D.offset K j χ)

/-- The last assertion of Lemma 3.3 with the actual glued logarithm. -/
theorem local_energy (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) {x : P} (hx : x ∈ K) {i : I} (hi : x ∈ (B.e i).source) :
    let v := D.localError K j χ i
    Tendsto v (𝓝[Kᶜ] x) (𝓝 0) ∧
      ∃ U ∈ 𝓝 (B.e i x).1, ∃ V ∈ 𝓝 (B.t i x),
        IsCompact U ∧ IsCompact V ∧ U ×ˢ V ⊆ (B.e i).target ∧
        IntegrableOn (fun p => ‖fderiv ℝ (fun z => v ((B.e i).symm z)) p‖ ^ 2 +
          (diskDensity (offTrace B K i) p.2 * v ((B.e i).symm p)) ^ 2)
          (U ×ˢ (V ∩ offTrace B K i)) volume := by
  obtain ⟨M⟩ := D.log_model hk A hx hi
  exact M.energy h hk hl hx hi

/-- The global conclusions of Lemma 3.3 without an input expansion. -/
theorem lemma_3_3 (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) :
    let r := D.offset K j χ
    Tendsto (D.E r) (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
    Tendsto (fun y => D.Q r y / D.E r y) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1) ∧
    IntegrableOn (fun y => ((D.Q r y - D.E r y) / Real.sqrt (1 + D.E r y)) ^ 2) Kᶜ fs := by
  let S := D.initial h hk hl A
  exact ⟨S.growth,S.ratio,S.forcing⟩

theorem lemma_4_1 (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) :
    let r := D.offset K j χ
    (∫⁻ x in Kᶜ, ENNReal.ofReal (D.Q r x) ∂fs) = ⊤ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, -C ≤ D.Q r x :=
  (D.initial h hk hl A).source_mass hk

/-- The only solver required for the barriers is the linear Poisson solver. -/
theorem barriers (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) (solve : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ) :
    Barriers (D.initial h hk hl A) Δ :=
  (D.initial h hk hl A).barriers hk solve

end Background

/-- A missed singular set provides the witness and the partition, before
any choice of geometric or uniformization data. -/
theorem Presents.reference_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧
      ∃ (n : ℕ) (j : Fin n → I) (χ : Fin n → P → ℝ), BoxPartition B K j χ ∧
        ∀ (Δ : Operator) (D : Background B Δ), DiskLifting B K →
        ∃ S : Initial B K, S.Q = D.Q (D.offset K j χ) ∧ S.E = D.E (D.offset K j χ) ∧
        (∫⁻ x in Kᶜ, ENNReal.ofReal (S.Q x) ∂fs) = ⊤ ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Kᶜ, -C ≤ S.Q x := by
  obtain ⟨K,hsub,hk⟩ := h.witness_of_leaf hp miss
  obtain ⟨n,j,χ,A⟩ := exists_boxPartition hk
  refine ⟨K,hsub,hk,n,j,χ,A,fun Δ D hl => ?_⟩
  exact ⟨D.initial h hk hl A,rfl,rfl,D.lemma_4_1 h hk hl A⟩

end Levi.CP2

namespace Levi.CP2.Manuscript
open Set Levi.FlowBox Levi.Reference Levi.Dirichlet
open scoped Manifold

/-- It suffices to solve the remaining equations for the specific functions
obtained by the preceding construction. The existence of these data for
each residual obstruction has not been established. -/
def RemainingInputs : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → ∀ h : Presents F B,
    ∀ K, ∀ e : ObstructionClass F B K,
    ∃ (Δ N : Operator) (D : Background B Δ) (hl : DiskLifting B K),
      PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ ∧
      ∀ {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} (A : BoxPartition B K j χ),
        let S := D.initial h e.1.witness hl A
        Barriers S Δ → ∃ u, Nonempty (Exhaustion S Δ N u) ∧
          (Corrected S Δ N u → Realized S Δ u ((d:ℝ)+2))

theorem minimal_of_inputs (a : RemainingInputs) : MinimalSetConjecture := by
  apply minimal_iff_restricted.mpr
  intro d I F B hr h K e
  obtain ⟨Δ,N,D,hl,hp,step⟩ := a F B hr h K e
  have hk := e.1.witness
  obtain ⟨_,_,_,A⟩ := exists_boxPartition hk
  obtain ⟨u,⟨ex⟩,realize⟩ := step A (D.barriers h hk hl A hp)
  have hc := ex.corrected hk.compact.isClosed
  obtain ⟨R,W,rR,aR,rW,aW,T,hT⟩ := realize hc
  exact (not_lt_of_ge (normal_square hk.compact hc hT)) (by positivity)

/-- The universal remaining input is as strong as the conjecture.
The reverse direction is vacuous because no obstruction then exists. -/
theorem inputs_iff_minimal : RemainingInputs ↔ MinimalSetConjecture :=
  ⟨minimal_of_inputs, fun h _ _ F B hr hp K hk =>
    False.elim (h F B hr hp K hk.1.exceptional)⟩

theorem theoremA_of_inputs (a : RemainingInputs) {d : ℕ} {I : Type}
    (F : Form d) (B : Boxes P I) (hr : F.Reduced) (h : Presents F B)
    (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  minimal_iff_closures.mp (minimal_of_inputs a) F B hr h p hp

theorem theoremB_of_inputs (a : RemainingInputs) (ct : ContactInput) (g : Globalization) :
    SmoothNonexistence :=
  smooth_of_extension (fun _ => extension_of_steps (preparation_of_contact ct) g)
    (minimal_of_inputs a)

end Levi.CP2.Manuscript
