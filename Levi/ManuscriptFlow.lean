import Levi.StraightFlow
import Levi.StraightProjective
import Levi.StraightAffine
import Levi.StraightAtlas

/-!
# Theorem A for a homogeneous form with no atlas supplied

The flow is obtained from the analytic inverse theorem in a Banach
space of continuous paths. On each projective chart its time direction
spans the kernel of the affine one-form at every regular point.
-/
namespace Levi.CP2
open Set Levi.FlowBox Bundle
variable {d : ℕ} {K : Set P}

/-- An atlas on the full nonsingular locus. -/
theorem Form.hasPresentation (F : Form d) :
    ∃ (I : Type) (B : Boxes P I), Presents F B := by
  apply straightening_of_boxes
  rintro p ⟨v,hv,hp,hn⟩
  have he : point v = p := (point_eq hv).trans hp
  obtain ⟨i,hi⟩ := chart_cover p
  have hv' := chart_normalize hv (i := i) (by rwa [he])
  have hF : F.A (rep i (chart i p)) ≠ 0 := by
    intro hz
    apply hn
    funext k
    calc
      F.A v k = F.A (v i • rep i ((chart i ∘ point) v)) k := congrArg (fun w => F.A w k) hv'
      _ = 0 := by rw [F.hom,Function.comp_apply,he,hz,Pi.zero_apply,mul_zero]
  obtain ⟨E,hx,ht,hs,hb⟩ := affine_straight ((vector_ne_iff F i _).mpr hF)
    (affine_flow F i _)
  obtain ⟨a,ha⟩ := projective_box F i E ht hs hb
  exact ⟨a,ha p hi hx⟩

theorem Form.hitsSingularities (F : Form d) : F.HitsSingularities := by
  obtain ⟨_,_,h⟩ := F.hasPresentation
  exact h.hitsSingularities

/-- In particular a regular point can be connected by tangent paths
to points arbitrarily close to a singularity. -/
theorem Form.closure_contains_zero (F : Form d) (p : P) :
    ∃ v : Vec, v ≠ 0 ∧ point v ∈ closure (F.pathLeaf p) ∧ F.A v = 0 := by
  obtain ⟨v,⟨hv,hp⟩,hz⟩ := F.hitsSingularities p
  exact ⟨v,hv,by rwa [point_eq hv],hz⟩

theorem Form.noSmoothTangent (F : Form d)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0) (ht : F.Tangent K) :
    ¬ SmoothLeviFlat K := by
  obtain ⟨_,_,h⟩ := F.hasPresentation
  exact h.noSmoothTangent reg ht

namespace Manuscript

theorem straightening : Straightening := by
  intro d F _
  exact F.hasPresentation

theorem theoremA_paths (F : Form d) (p : P) :
    ∃ v : Vec, v ≠ 0 ∧ point v ∈ closure (F.pathLeaf p) ∧ F.A v = 0 :=
  F.closure_contains_zero p

theorem theoremB_of_contact_and_extension (ct : LocalContactInput)
    (mer : MeromorphicInput) : SmoothNonexistence :=
  theoremB_of_contact_germs ct mer straightening

end Manuscript
end Levi.CP2
