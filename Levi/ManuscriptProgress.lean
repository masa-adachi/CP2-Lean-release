import Levi.ProjectiveLift
import Levi.ShiftedDomain
import Levi.LocalContactReduction
import Levi.ClearedSlope
import Levi.MatchesPropagation
import Levi.SlopePatch

/-!
# The remaining geometric and elliptic constructions

The input for a single potential consists of pointwise frames, a smooth
local lift, and local Stokes data for the specified cutoffs. The energy
proofs are built before the partitions are used. All global statements
in the last section are conditional implications or equivalences.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Dirichlet
open scoped Manifold

variable {I : Type} {B : Boxes P I} {K : Set P} {Δ N : Operator} {u : P → ℝ}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d} {k : ℝ}

namespace Background

variable (D : Background B Δ)

/-- The same prescribed tests will be used for every corrected potential. -/
def tests (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    MetricCutoffs K (D.initial h hk (disk_lifting hk) A).rootWeight :=
  Classical.choice (D.metric_cutoffs h hk A)

/-- What remains for Proposition 4.2 on a fixed complement.
The last field concerns bounded domains only. -/
structure EllipticInput (S : Initial B K) (Δ N : Operator) : Prop where
  poisson : PoissonSolver 𝓘(ℝ, ℂ × ℂ) fs Δ
  lap : JetAction Δ
  grad : JetAction N
  boundedDomains : Nonempty (ShiftedExhaustion S Δ N)

theorem proposition_4_2 (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ)
    (solver : EllipticInput (D.initial h hk (disk_lifting hk) A) Δ N) :
    ∃ u, Corrected (D.initial h hk (disk_lifting hk) A) Δ N u := by
  obtain ⟨L⟩ := solver.boundedDomains
  exact L.corrected hk solver.poisson solver.lap solver.grad

end Background

namespace Manuscript

/-- No integral estimate, decay rate, differential equation for q,
or trace-free identity is requested here. The comparison for the
lift concerns two ordinary local norms. -/
def FormInput (S : Initial B K) (Δ : Operator) (u : P → ℝ) (k : ℝ)
    (q : I → PlanePair → ℝ) (c : MetricCutoffs K S.rootWeight) : Prop :=
  ∃ (R W : Type) (_ : Ring R) (_ : Algebra ℂ R) (_ : NormedRing W) (_ : NormedAlgebra ℂ W),
    ∃ T : FrameField S Δ u R W, LiftBounds B K q T.a T.b ∧
      ∀ hi : T.FinitePair, Nonempty (CutRealization k (T.weighted hi) c)

theorem realized_of_forms (D : Background B Δ) (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hn : GradientIdentity Δ N) (L : BoxDivergence D)
    (hf : FormInput (D.initial h hk (disk_lifting hk) A) Δ u k
      (fun i => D.plaqueQ K j χ i u) (D.tests h hk A)) :
    Realized (D.initial h hk (disk_lifting hk) A) Δ u k := by
  obtain ⟨R,W,rR,aR,rW,aW,T,hs,hcut⟩ := hf
  have hi := T.finite_of_lift hu hn L hs
  obtain ⟨r⟩ := hcut hi
  exact ⟨R,W,rR,aR,rW,aW,_,T.matches_metric hi (D.tests h hk A) r⟩

/-- The three groups of hypotheses for a single fixed saturated set:
coordinate geometry, linear elliptic theory, and local differential forms. -/
structure ProjectiveSteps (D : Background B Δ) (N : Operator) (h : Presents F B)
    (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) (k : ℝ) : Prop where
  divergence : Nonempty (BoxDivergence D)
  gradient : GradientIdentity Δ N
  solver : Background.EllipticInput (D.initial h hk (disk_lifting hk) A) Δ N
  forms : ∀ u, Corrected (D.initial h hk (disk_lifting hk) A) Δ N u →
    FormInput (D.initial h hk (disk_lifting hk) A) Δ u k
      (fun i => D.plaqueQ K j χ i u) (D.tests h hk A)

theorem proposition_2_2 {D : Background B Δ} {h : Presents F B} {hk : B.atlas.Witness K}
    {A : BoxPartition B K j χ} (H : ProjectiveSteps D N h hk A k) : k^2 ≤ 0 := by
  obtain ⟨u,hu⟩ := D.proposition_4_2 h hk A H.solver
  obtain ⟨L⟩ := H.divergence
  obtain ⟨R,W,rR,aR,rW,aW,T,hT⟩ := realized_of_forms D h hk A hu H.gradient L (H.forms u hu)
  exact normal_square hk.compact hu hT

/-- Only one finite partition for each remaining obstruction is required. -/
def ProjectiveInputs : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → ∀ h : Presents F B,
    ∀ K, ∀ e : ObstructionClass F B K,
    ∃ (Δ N : Operator) (D : Background B Δ)
      (n : ℕ) (j : Fin n → I) (χ : Fin n → P → ℝ) (A : BoxPartition B K j χ),
        ProjectiveSteps D N h e.1.witness A ((d:ℝ)+2)

theorem minimal_of_projective (a : ProjectiveInputs) : MinimalSetConjecture := by
  apply minimal_iff_restricted.mpr
  intro d I F B hr h K e
  obtain ⟨_,_,_,_,_,_,_,H⟩ := a F B hr h K e
  exact (not_lt_of_ge (proposition_2_2 H)) (by positivity)

/-- The reverse direction is vacuous. This equivalence is included to
make the logical status of the universal input explicit. -/
theorem projective_iff_minimal : ProjectiveInputs ↔ MinimalSetConjecture :=
  ⟨minimal_of_projective,fun h _ _ F B hr hp K e => False.elim (h F B hr hp K e.1.exceptional)⟩

theorem theoremA_of_projective (a : ProjectiveInputs) (F : Form d) (B : Boxes P I)
    (hr : F.Reduced) (h : Presents F B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  minimal_iff_closures.mp (minimal_of_projective a) F B hr h p hp

theorem theoremB_of_projective (a : ProjectiveInputs) (ct : LocalContactInput)
    (g : Globalization) : SmoothNonexistence :=
  smooth_of_extension (fun _ => extension_of_local_contact ct g) (minimal_of_projective a)

end Manuscript
end Levi.CP2

namespace Levi.CP2.Manuscript
open Set Levi.FlowBox

/-- The straightening step for nonsingular points of reduced forms.
This is independent of the choice of real hypersurface. -/
def Straightening : Prop :=
  ∀ {d : ℕ} (F : Form d), F.Reduced → ∃ (I : Type) (B : Boxes P I), Presents F B

/-- The §8 extension problem at one slope chart. A smaller open set
suffices for the radial identities of the two germs. There is no request
for polynomiality, a projective foliation, or agreement on the collar. -/
def MeromorphicInput : Prop :=
  ∀ K, SmoothLeviFlat K → IsConnected K →
    ∀ V, IsOpen V → IsConnected V → K ⊆ V →
    ∀ L, (∀ y ∈ V, LineAt L y) → Carries K L →
    ∀ (τ : Equiv.Perm (Fin 3)) (S : Set P), IsOpen S → S.Nonempty → S ⊆ V →
      (∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source) →
      ∃ T ⊆ S, IsOpen T ∧ T.Nonempty ∧ SlopeGerms τ T L

theorem globalization_of_germs (mer : MeromorphicInput) (flow : Straightening) :
    Globalization := by
  intro K hK hc U ho hs L hl hm
  obtain ⟨V,hV,hcV,hKV,hVU⟩ := connected_collar hc ho hs
  have hL : ∀ y ∈ V, LineAt L y := fun y hy => hl _ (hVU hy)
  obtain ⟨τ,S,hS,hne,hSV,hp⟩ := slope_patch hV hcV.nonempty hL
  obtain ⟨T,hTS,hT,hne',hg⟩ := mer K hK hc V hV hcV hKV L hL hm τ S hS hne hSV hp
  have hTV := hTS.trans hSV
  obtain ⟨d,F,hr,he⟩ := hg.reduced hT (fun _ hy => hp _ (hTS hy)) (fun _ hy => hL _ (hTV hy))
  obtain ⟨I,B,h⟩ := flow F hr
  exact ⟨d,I,F,B,hr,h,V,V,hV,hKV,hVU,Subset.rfl,subset_closure,
    he.propagate hT hne' hTV hV hcV hL⟩

/-- Theorem B from Theorem A and the remaining extension inputs. -/
theorem smooth_of_germs (a : MinimalSetConjecture) (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  smooth_of_extension (fun _ => extension_of_local_contact ct (globalization_of_germs mer flow)) a

theorem theoremB_of_germs (a : ProjectiveInputs) (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  smooth_of_germs (minimal_of_projective a) ct mer flow

end Levi.CP2.Manuscript
