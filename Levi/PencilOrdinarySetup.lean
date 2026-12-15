import Levi.PencilCriticalAssembly
import Levi.PencilMotionGlue

/-!
# Fixed ordinary domains with moving collars

The omitted points in a solved pencil are arbitrary. A transverse
intersection is never isolated, so even if the deleted point lies
on the real cut, each of the two domains has a nonempty frontier.
Joint continuity and a holomorphic motion of this frontier follow
from the actual solutions and the transverse charts.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec} {z : ℂ}

structure SolvedPencil.OrdinaryDomain (S : SolvedPencil F M) (z a : ℂ) (D : Set ℂ) : Prop where
  nonempty : D.Nonempty
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  straight : StraightBoundary D
  inside : ∀ w ∈ D, omittedPoint z a w ∉ M
  edge : ∀ w ∈ frontier D, omittedPoint z a w ∈ M
  cont : ∀ w ∈ D, ContinuousAt (S.localU a) (z,w)
  motion : Nonempty (CollarMotion (omittedFamily F a (S.localU a)) (omittedReal M a) z (frontier D))

private theorem other_intersection {c : ℂ} (a : ℂ) (hm : affinePoint (z,c) ∈ M)
    {s : ℂ → ℂ} (hs : AnalyticAt ℂ s c) (hn : deriv s c ≠ 0)
    (he : ∀ᶠ y in 𝓝 c, affinePoint (z,y) ∈ M ↔ (s y).im = 0) :
    ∃ b, b ≠ a ∧ affinePoint (z,b) ∈ M := by
  by_cases h : c = a
  · subst a
    have hi := he.self_of_nhds.mp hm
    have hstrict : HasStrictDerivAt s (deriv s c) c :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (hs.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
        hs.deriv.continuousAt
    have hw : ∀ᶠ y in 𝓝 (s c), ∃ b, s b = y ∧ (affinePoint (z,b) ∈ M ↔ y.im = 0) := by
      rw [← hstrict.map_nhds_eq hn,eventually_map]
      exact he.mono fun b hb => ⟨b,rfl,hb⟩
    have ht : Tendsto (fun x : ℝ => s c + x) (𝓝[≠] 0) (𝓝 (s c)) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
        |>.const_add (s c) |>.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    obtain ⟨x,⟨b,hb,hb'⟩,hx⟩ := ((ht.eventually hw).and self_mem_nhdsWithin).exists
    refine ⟨b,?_,hb'.mpr (by simp [hi])⟩
    rintro rfl
    exact hx (by simpa using hb.symm)
  exact ⟨c,h,hm⟩

/-- Every selected side chart on every ordinary member supplies a fixed
domain with a holomorphically transported collar. -/
theorem GenericCenter.ordinary_domain (hc : GenericCenter F M v w u)
    (hs : SmoothLeviFlat M) (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (h : RealBoxes F M) (sides : PencilSides M)
    (htr : TangentTransverse F M v) (hj : SimpleContacts F M v)
    (S : SolvedPencil (centeredForm F v w u) (recenter M v w u))
    (hz : z ∉ badParameters (centeredForm F v w u) (recenter M v w u)) (i : Bool) :
    S.OrdinaryDomain z ((S z hz).domains.a i) ((S z hz).domains.D i) := by
  obtain ⟨_,_,hB⟩ := F.hasPresentation
  have hmeet := hc.affine_meets hB (hB.smooth_regular_compact hs hr ht) z
  have hg := hc.geometry htr hs.compact (hc.normalized.simple_of_jet hj)
    (h.straighten hr hc.normalized)
  have hk := hc.closed_bad htr hs.compact hj hr h
  have C := h.fiberControl hr hc.normalized (sides.recenter hc.normalized)
    hg.compact.isClosed hg.offCenter S hmeet
  let A := (S z hz).domains
  have edge (y : ℂ) (hy : y ∈ frontier (A.D i)) :
      omittedPoint z (A.a i) y ∈ recenter M v w u := by
    rw [A.exactBoundary] at hy
    exact hy
  have inside (y : ℂ) (hy : y ∈ A.D i) : omittedPoint z (A.a i) y ∉ recenter M v w u := by
    intro hm
    have he : y ∈ frontier (A.D i) := by rw [A.exactBoundary]; exact hm
    rw [(A.opened i).frontier_eq] at he
    exact he.2 hy
  have hb : IsCompact (frontier (A.D i)) :=
    (A.bounded i).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine ⟨?_,A.opened i,A.bounded i,(S z hz).straight i,inside,edge,
    fun _ hy => C.local_continuous hk hz (inside _ hy),
    h.leaf_motion hr hc.normalized _ hb edge (fun _ hy => omittedP_ne hg.offCenter hz (edge _ hy))⟩
  obtain ⟨c,hm⟩ := hmeet
  obtain ⟨s,ha,hn,he⟩ := h.affine_boundary hr hc.normalized hm
    (fun h₀ => hz (.inr ⟨(z,c),⟨hm,h₀⟩,rfl⟩))
  obtain ⟨b,hb',hmb⟩ := other_intersection (A.a i) hm ha hn he
  have hfr : (b-A.a i)⁻¹ ∈ frontier (A.D i) := by
    rw [A.exactBoundary,mem_preimage,omittedPoint_eq z hb']
    exact hmb
  by_contra h₀
  have he' : A.D i = ∅ := Set.not_nonempty_iff_eq_empty.mp h₀
  simp [he'] at hfr

end Levi.ConePencil
