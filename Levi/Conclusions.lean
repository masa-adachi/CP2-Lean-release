import Levi.Applications
import Levi.Integration
import Levi.FlowBox
import Levi.Gauss
import Levi.Flat

/-!
# Conditional theorems for actual complex flow boxes

The direct collar argument (III–IV) and the route through a compact
saturated set (V) are independent. The geometric inputs are not hidden
as typeclass instances. In particular `onWitness` below is a substantial
construction problem, not a proved property of complex surfaces.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open Levi.Forms Levi.Chern Levi.FlowBox Levi.Applications Levi.Integration

namespace Levi.Conclusions

variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {B : Boxes X I} {K : Set X} {vol : Measure X} {s n : ℝ}

variable {R W : Type*} [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

/-- The direct route, indexed by the candidate hypersurface.
Chern–Weil is assumed for the reference connection, exact integrals
are assumed for the two specific primitives (not for arbitrary forms).
The cutoff hypothesis is the strip data, not the L² limit. -/
structure BoundaryData (vol : Measure X) (K : Set X) (s : ℝ)
    (R W : Type*) [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] where
  J : ℕ → ↥(Kᶜ : Set X) → Jet
  L : ∀ j x, Frame R W (J j x)
  iRef : ∀ j, Integrable (fun x => (L j x).ref) (outside vol K)
  normRef : ∀ j, (∫ x, (L j x).ref ∂(outside vol K)) = cw s
  exact₁ : ∀ j, ExactIntegral (outside vol K) (fun x => (L j x).first)
  exact₂ : ∀ j, ExactIntegral (outside vol K) (fun x => (L j x).second)
  C : ℝ
  hC : 0 ≤ C
  t : ℕ → ℝ
  ht : Tendsto t atTop (𝓝 0)
  strips : ∀ j, Barrier.Cutoff (outside vol K) (t j) C (fun x => (J j x).residual)

def BoundaryData.toCollar (A : BoundaryData vol K s R W) :
    Collar (outside vol K) s where
  J := A.J
  K := A.C
  t := A.t
  nonneg := A.hC
  tendsto := A.ht
  stokes j := smooth_stokes (A.L j) (A.iRef j) (A.normRef j) (A.exact₁ j) (A.exact₂ j)
  cutoff := A.strips

omit [TopologicalSpace X] in
theorem boundary_square [IsFiniteMeasure vol] (A : BoundaryData vol K s R W) :
    s ≤ 0 := A.toCollar.nonpos

theorem no_levi_flat_by_collar [IsFiniteMeasure vol] {h : ℝ}
    (hh : 0 < h) (hn : 0 < n*h)
    (onBoundary : ∀ M, B.LeviFlat M → Nonempty (BoundaryData vol M (n^2) R W)) :
    ¬ B.LeviFlat K := by
  intro hK
  obtain ⟨A⟩ := onBoundary K hK
  exact degree_obstruction hh hn rfl ⟨A.toCollar⟩

/-- Contracting transverse chains, instead of assuming analytic equations.
One still needs a holomorphic atlas extending the Levi distribution. -/
theorem no_contracting_set [IsFiniteMeasure vol] {h : ℝ}
    (hh : 0 < h) (hn : 0 < n*h)
    (onBoundary : ∀ M, B.LeviFlat M → Nonempty (BoundaryData vol M (n^2) R W))
    (hne : K.Nonempty) (hc : IsCompact K) :
    ¬ ∀ x ∈ K, B.ContractingAt K x :=
  fun hg => no_levi_flat_by_collar hh hn onBoundary (B.of_contracting hne hc hg)

/-- The construction in Part V concerns arbitrary witnesses including ones
without a smooth collar. The scalar Stokes expansion is *proved* from
local differential-algebra identities and exact compact-cut Stokes. -/
def OnWitness (B : Boxes X I) (vol : Measure X) (s : ℝ)
    (R W : Type*) [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W] : Prop :=
  ∀ M, B.atlas.Witness M → Nonempty (SingularGeometry (outside vol M) s R W)

theorem OnWitness.supplies (A : OnWitness B vol s R W) :
    SuppliesMetrics B.atlas vol s := by
  intro M hM
  obtain ⟨S⟩ := A M hM
  exact ⟨S.toSingular⟩

theorem no_levi_flat_by_witness [T2Space X]
    (hs : 0 < s) (onWitness : OnWitness B vol s R W) : ¬ B.LeviFlat K := by
  intro hK
  obtain ⟨S⟩ := onWitness K hK.witness
  exact not_lt.mpr S.nonpos hs

section RankOne

variable [T2Space X] [PreconnectedSpace X]

/-- The exceptional-set conclusion needs no a priori regularity of the
transverse trace. -/
theorem no_exceptional_minimal_set (num : RankOne B.atlas n)
    (onWitness : OnWitness B vol (n^2) R W) : ∀ M, ¬ B.atlas.Exceptional M :=
  no_exceptional num onWitness.supplies

theorem leaf_closure [CompactSpace X] (num : RankOne B.atlas n)
    (onWitness : OnWitness B vol (n^2) R W) (x : X) (hx : B.atlas.regular x) :
    (closure (B.atlas.leaf x) ∩ B.atlas.singular).Nonempty :=
  closure_intersects num onWitness.supplies x hx

end RankOne

section Torus
variable [T2Space X] [AddCommGroup X] [ContinuousAdd X] {E D : Type*}
  [AddCommGroup E] [TopologicalSpace D] [T2Space D]

/-- A vertical fiber after the intersection argument. This does not give
a global normal form for all hypersurfaces on complex tori. -/
theorem vertical_coset [IsFiniteMeasure vol] (hK : B.LeviFlat K)
    (A : BoundaryData vol K s R W) (L : Gauss.BaseLocus X s)
    (P : L.points = ∅ → Gauss.RegularFibers B.atlas K E D) :
    ∃ p : X →+ E, Function.Surjective p ∧ ∃ b, {x | p x = b} ⊆ K :=
  Gauss.torus_fiber A.toCollar L P hK.compact.isClosed hK.saturated

/-- A complex line in a given covering presentation. The regular-fiber
input has to identify the kernel as the image of a nonconstant complex
line. No uniformization theorem is invoked implicitly. -/
theorem lifted_line [IsFiniteMeasure vol] (hK : B.LeviFlat K)
    (A : BoundaryData vol K s R W) (L : Gauss.BaseLocus X s)
    (P : L.points = ∅ → Gauss.RegularFibers B.atlas K E D)
    (cover : (ℂ × ℂ) →+ X) (onto : Function.Surjective cover)
    (kernel : ∀ h : L.points = ∅, ∃ v : ℂ →L[ℂ] (ℂ × ℂ),
      (∃ z, cover (v z) ≠ 0) ∧ ∀ z, (P h).p (cover (v z)) = 0) :
    ∃ (a : ℂ × ℂ) (v : ℂ →L[ℂ] (ℂ × ℂ)), v ≠ 0 ∧
      (∃ z, cover (a + v z) ≠ cover a) ∧ ∀ z, cover (a + v z) ∈ K := by
  have h := L.free (boundary_square A)
  obtain ⟨b, hb⟩ := Gauss.vertical_fiber (P h) hK.compact.isClosed hK.saturated
  obtain ⟨x,hx⟩ := (P h).onto b
  obtain ⟨a, rfl⟩ := onto x
  obtain ⟨v,⟨z,hz⟩,hk⟩ := kernel h
  refine ⟨a,v,?_,⟨z,?_⟩,?_⟩
  · intro he
    simp [he] at hz
  · rw [map_add]
    exact fun he => hz (add_left_cancel (he.trans (add_zero _).symm))
  · intro w
    apply hb
    change (P h).p (cover (a + v w)) = b
    rw [map_add, map_add, hx, hk, add_zero]

end Torus

section Trace
variable {Z J T P : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace T]
    [AddCommGroup P] [Module ℝ P]

/-- The finite-chain condition in the separation theorem follows from
the same atlas definition used for the minimal-set reduction. -/
theorem trace_from_atlas (F : Minimal.Atlas Z J T)
    (D : P →ₗ[ℝ] C(Z, ℝ)) (b : C(Z, ℝ))
    (hb : ∀ x, 0 ≤ b x) (hl : ∀ x, ∃ y ∈ F.leaf x, 0 < b y)
    (test : ∀ x y, F.step x y → ∀ U : Set Z, IsOpen U → y ∈ U → x ∉ U →
      Nonempty (Flat.PlaqueData D x U)) :
    ∃ h : P, ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ b x - D h x :=
  Flat.uniform_trace_of_plaques (leaf := fun x y => y ∈ F.leaf x) (link := F.step)
    hb hl (fun _ _ h => Relation.TransGen.to_reflTransGen h) test

end Trace
end Levi.Conclusions
