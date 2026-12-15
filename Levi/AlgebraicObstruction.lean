import Levi.AlgebraicLeaf
import Levi.Least
import Levi.LowDegree

/-!
# The invariant algebraic curve case in the complex projective plane

All degrees and singular or reducible invariant curves are allowed.
The only structure on the foliation used here is its presentation by
a homogeneous form and compatible flow boxes. No transverse metric,
Stokes formula, Bott vanishing or topological degree formula is assumed.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {d q : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- Existence of a nontrivial invariant curve, with setwise invariance.
The functions are polynomial by Levi.EntirePolynomial.exists_eval. -/
def HasInvariantCurve (B : Boxes P I) : Prop :=
  ∃ (q : ℕ) (g : Vec → ℂ), Differentiable ℂ g ∧
    (∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) ∧
    (∃ v, g v ≠ 0) ∧ B.atlas.Saturated (zeros g)

/-- The Zariski density conclusion in homogeneous coordinates. -/
def DenseCone (K : Set P) : Prop :=
  ∀ (q : ℕ) (g : Vec → ℂ), Differentiable ℂ g →
    (∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) →
    (∀ v ∈ cone K, g v = 0) → ∀ v, g v = 0

theorem Presents.dense_cone (h : Presents F B) (hK : B.atlas.RegularCompact K) :
    DenseCone K := by
  intro n g hg hom hz x
  by_contra he
  obtain ⟨S,hs,hS⟩ := B.atlas.exists_exceptional hK
  obtain ⟨m,G,hir,hG,hzG,hmin⟩ := h.hol.least hS g hg hom ⟨x,he⟩
    (fun v hv => hz v (cone_mono hs hv))
  obtain ⟨f,hf,hfhom,hz',v,hv⟩ := h.descend hS hir hG hzG
  exact hv (hmin m f hf hfhom hz' (Nat.lt_succ_self _) v)

/-- This eliminates the compact-leaf hypothesis in the topological
reduction. Compactness and single plaques give a finite graph cover,
then a homogeneous relation by interpolation. -/
theorem Presents.no_compact_leaf (h : Presents F B) : B.atlas.NoCompactLeaf := by
  intro p hp
  have hk : B.atlas.RegularCompact (B.atlas.leaf p) :=
    ⟨⟨p,B.atlas.self_leaf hp.1⟩,hp.2.1,fun _ hq => B.atlas.regular_of_leaf hq,
      B.atlas.leaf_saturated p⟩
  obtain ⟨n,g,hg,_,hom,⟨v,hv⟩,hz⟩ := h.hol.compactLeaf_algebraic hp
  apply hv
  apply h.dense_cone hk n g hg hom _ v
  rintro w ⟨hw,hm⟩
  exact hz w hw hm

theorem Presents.curve_contradiction (h : Presents F B) (inv : HasInvariantCurve B) :
    ¬ B.atlas.RegularCompact K := by
  intro hK
  obtain ⟨n,g,hg,hom,⟨v,hv⟩,hs⟩ := inv
  have hk := h.restrict_zeros hK hg hom hs
  apply hv
  apply h.dense_cone hk n g hg hom _ v
  rintro w ⟨hw,_,hz⟩
  exact (mem_zero_scalar hom hw).mp hz

theorem Presents.no_exceptional_of_curve (h : Presents F B) (inv : HasInvariantCurve B) :
    ∀ K, ¬ B.atlas.Exceptional K :=
  fun _ hK => h.curve_contradiction inv hK.toRegularCompact

theorem Presents.closure_of_curve (h : Presents F B) (inv : HasInvariantCurve B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (h.no_exceptional_of_curve inv)

theorem Presents.no_levi_flat_of_curve (h : Presents F B) (inv : HasInvariantCurve B) :
    ¬ B.LeviFlat K := fun hK => h.curve_contradiction inv hK.regular_compact

/-- An algebraic input in the form of cofactor identities is also enough.
Here even saturation of the curve is derived. -/
theorem Presents.curve_of_darboux (h : Presents F B) {g : Vec → ℂ}
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hne : ∃ v, g v ≠ 0) (hd : Darboux F g) : HasInvariantCurve B :=
  ⟨q,g,hg,hom,hne,h.darboux_zero (Levi.EntirePolynomial.analyticAt g hg hom) hom hd⟩

theorem Presents.closure_of_darboux (h : Presents F B) {g : Vec → ℂ}
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hne : ∃ v, g v ≠ 0) (hd : Darboux F g) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  h.closure_of_curve (h.curve_of_darboux hg hom hne hd)

/-- Exact remaining case, bundled only for inspection. -/
structure Remaining (F : Form d) (B : Boxes P I) (K : Set P) : Prop where
  exceptional : B.atlas.Exceptional K
  high_degree : 2 ≤ d
  no_curve : ¬ HasInvariantCurve B
  dense : DenseCone K
  witness : B.atlas.Witness K
  perfect : ∀ p ∈ K, ∀ i, p ∈ B.atlas.U i →
    B.atlas.coord i p ∈ closure (B.atlas.trace K i \ {B.atlas.coord i p})
  polar : ∀ w : Vec, ∃ v : Vec, ∃ hv : v ≠ 0, mk v hv ∈ K ∧ (∑ j, F.A v j * w j) = 0

theorem Presents.remaining (h : Presents F B) (hK : B.atlas.Exceptional K) :
    Remaining F B K where
  exceptional := hK
  high_degree := by
    by_contra hlt
    exact h.no_exceptional_low_degree (by omega) K hK
  no_curve := fun inv => h.no_exceptional_of_curve inv K hK
  dense := h.dense_cone hK.toRegularCompact
  witness := B.atlas.exceptional_witness h.singular h.no_compact_leaf hK
  perfect := fun _ hp _ hi => B.atlas.perfect_trace h.no_compact_leaf hK hp hi
  polar := h.polar hK.toRegularCompact

theorem Presents.closure_iff (h : Presents F B) :
    (∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) ↔
    ∀ K, ¬ Remaining F B K := by
  rw [← B.atlas.no_exceptional_iff]
  exact ⟨fun he K hK => he K hK.exceptional,fun he K hK => he K (h.remaining hK)⟩

end Levi.CP2
