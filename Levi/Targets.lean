import Levi.RealAlgebraic
import Levi.RealDense
import Levi.PerfectSection
import Levi.Reduced
import Levi.Complement

/-!
# The two questions and proved reductions in the projective plane

The first two declarations are propositions, not proofs. A presentation
includes the homogeneous coefficients and the compatible flow boxes on
the regular locus. A standalone smooth hypersurface has only its own
smooth foliated charts. `Extends` below is a separate mathematical property.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial
open MeasureTheory

/-- The smooth question, in local smooth foliated coordinates. -/
def SmoothNonexistence : Prop := ∀ K : Set P, ¬ SmoothLeviFlat K

/-- The exceptional minimal set conjecture, for reduced homogeneous
presentations on CP². Charts can be indexed by any small type. -/
def MinimalSetConjecture : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → Presents F B →
    ∀ K, ¬ B.atlas.Exceptional K

/-- A smooth Levi-flat admits a global tangent foliation regular along K. -/
def Extends (K : Set P) : Prop :=
  ∃ (d : ℕ) (I : Type) (F : Form d) (B : Boxes P I),
    F.Reduced ∧ Presents F B ∧ (∀ v (hv : v ≠ 0), mk v hv ∈ K → F.A v ≠ 0) ∧ F.Tangent K

/-- Real Zariski density here means absence of a nonzero real-valued
bihomogeneous equation on the punctured cone. -/
def RealDense (K : Set P) : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ),
    (∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) y) G = c ^ (q+1) * eval (Sum.elim x y) G) →
    (∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0) →
    (∀ x ∈ cone K, eval (Sum.elim x (star x)) G = 0) → G = 0

variable {K : Set P} {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I}

theorem SmoothLeviFlat.realDense (h : SmoothLeviFlat K) : RealDense K :=
  fun _ _ hom hr hz => by_contra fun hn =>
    no_real_algebraic (fun c x y => hom c x (star y)) hr hn hz h

theorem Presents.realDense (h : Presents F B) (hK : B.atlas.RegularCompact K) : RealDense K :=
  fun _ _ => h.real_polynomial_zero hK _

/-- Direct implication for a foliated smooth hypersurface. No normal
form by holomorphic transverse coordinates is required. -/
theorem Presents.no_smooth_of_curve (h : Presents F B) (inv : HasInvariantCurve B)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0)
    (ht : F.Tangent K) : ¬ SmoothLeviFlat K :=
  fun hs => h.curve_contradiction inv (h.smooth_regular_compact hs reg ht)

theorem Presents.no_smooth_low_degree (h : Presents F B) (hdeg : d ≤ 1)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0)
    (ht : F.Tangent K) : ¬ SmoothLeviFlat K :=
  fun hs => h.no_regular_compact_low_degree hdeg (h.smooth_regular_compact hs reg ht)

/-- A leaf with a closure avoiding singularities has a unique minimal set
inside its closure. This set satisfies all of the geometric restrictions
and is real Zariski dense. -/
theorem Presents.counterexample (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃! S, S ⊆ closure (B.atlas.leaf p) ∧ Remaining F B S ∧ RealDense S ∧ IsConnected S := by
  obtain ⟨S,hs,hS⟩ := B.atlas.exists_exceptional (B.atlas.regular_compact_of_leaf hp miss)
  exact ⟨S,⟨hs,h.remaining hS,h.realDense hS.toRegularCompact,
    h.hol.regular_connected hS.toRegularCompact⟩,
    fun _ hu => h.hol.exceptional_unique hu.2.1.exceptional hS⟩

theorem minimal_iff_closures :
    MinimalSetConjecture ↔ ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I),
      F.Reduced → Presents F B →
      ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  ⟨fun h _ _ F B hr hp => B.atlas.no_exceptional_iff.mp (h F B hr hp),
   fun h _ _ F B hr hp => B.atlas.no_exceptional_iff.mpr (h F B hr hp)⟩

/-- A compact smooth counterexample with the extension would produce
a concrete exceptional minimal set. The extension is not derived here. -/
theorem SmoothLeviFlat.obstructs_minimal (hK : SmoothLeviFlat K) (ext : Extends K) :
    ¬ MinimalSetConjecture := by
  rintro he
  obtain ⟨_,_,F,B,hr,h,reg,ht⟩ := ext
  obtain ⟨S,_,hS⟩ := B.atlas.exists_exceptional (h.smooth_regular_compact hK reg ht)
  exact he F B hr h S hS

theorem smooth_of_extension (ext : ∀ K, SmoothLeviFlat K → Extends K)
    (minimal : MinimalSetConjecture) : SmoothNonexistence :=
  fun K hk => hk.obstructs_minimal (ext K hk) minimal

/-- The residual class of potential exceptional sets. -/
def ObstructionClass (F : Form d) (B : Boxes P I) (K : Set P) : Prop :=
  Remaining F B K ∧ RealDense K ∧ IsConnected K

theorem minimal_iff_restricted :
    MinimalSetConjecture ↔
    ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → Presents F B →
      ∀ K, ¬ ObstructionClass F B K := by
  constructor
  · exact fun h _ _ F B hr hp K hk => h F B hr hp K hk.1.exceptional
  · intro hr d I F B red hp K hk
    exact hr F B red hp K ⟨hp.remaining hk,hp.realDense hk.toRegularCompact,
      hp.hol.regular_connected hk.toRegularCompact⟩

/-- The analytic obstruction in the branch that remains. A quantitative
lower bound for *each* admissible test, without presupposing a sequence
giving a contradiction. The square uses the magnitude m = 2(d+2) for O(d+2). -/
theorem ObstructionClass.test_bound {R W : Type*} [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]
    (h : ObstructionClass F B K)
    (T : Levi.Complement.Test K (2 * ((d : ℝ) + 2)) R W) :
    2 * (2 * ((d : ℝ) + 2)) ^ 2 * (∫ x, Levi.Reference.rho x) ≤ T.error + 5 * T.cost :=
  T.lower_bound h.1.exceptional.compact (by positivity)

end Levi.CP2
