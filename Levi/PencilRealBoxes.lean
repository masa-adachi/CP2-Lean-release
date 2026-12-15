import Levi.PencilIncidence
import Levi.PencilInflection
import Levi.PencilAssembly
import Levi.ManuscriptFlow

/-!
# Local real plaques in the original projective coordinates

An immersed holomorphic parametrization, real on its transversal, serves
two purposes. It lets us exclude inflections for the entire pencil, and
also produces the real first integrals at real tangencies.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set MeasureTheory

variable {d : ℕ} {F : Form d} {M : Set P} {v w u x : Vec}

/-- The local data are independent of the choice of center. -/
structure RealBox (F : Form d) (M : Set P) where
  L : ℂ × ℂ → Vec
  source : Set (ℂ × ℂ)
  target : Set P
  openS : IsOpen source
  openT : IsOpen target
  hol : ∀ p ∈ source, AnalyticAt ℂ L p
  nonzero : ∀ p ∈ source, L p ≠ 0
  immersion : ∀ p ∈ source, ∀ e, ∀ c : ℂ, fderiv ℂ L p e = c • L p → e = 0
  real : ∀ p ∈ source, point (L p) ∈ M ↔ p.1.im = 0
  tangent : ∀ p ∈ source, pairing F (L p) (fderiv ℂ L p (0,1)) = 0
  covers : ∀ x ∈ M, x ∈ target → ∃ p ∈ source, point (L p) = x

def RealBoxes (F : Form d) (M : Set P) : Prop :=
  ∀ x ∈ M, ∃ D : RealBox F M, x ∈ D.target

namespace RealBox
variable (D : RealBox F M) {p : ℂ × ℂ}

def leaf (t z : ℂ) := D.L (t,z)

theorem leaf_deriv (hp : p ∈ D.source) :
    deriv (D.leaf p.1) p.2 = fderiv ℂ D.L p (0,1) :=
  ((D.hol p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem leaf_analytic (hp : p ∈ D.source) : AnalyticAt ℂ (D.leaf p.1) p.2 :=
  (D.hol p hp).comp (f := fun z => (p.1,z)) (analyticAt_const.prod analyticAt_id)

theorem frame (hp : p ∈ D.source) (hr : F.A (D.L p) ≠ 0) :
    LineFrame (tangentLine F (D.L p)) (D.L p) (deriv (D.leaf p.1) p.2) := by
  obtain ⟨_,_,hf,_⟩ := regular_frame (F := F) (D.nonzero _ hp) hr
  rw [D.leaf_deriv hp]
  refine ⟨hf.ne,hf.left,(tangentLine_apply _ _ _).trans (D.tangent p hp),
    linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
  · intro h
    have he := D.immersion p hp (0,1) 0 (by rw [zero_smul]; exact h)
    exact one_ne_zero (congrArg Prod.snd he : (1:ℂ) = 0)
  · intro c he
    change c • fderiv ℂ D.L p (0,1) = D.L p at he
    have hc : c ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at he
      exact D.nonzero _ hp he.symm
    have h := D.immersion p hp (0,1) c⁻¹ (by rw [← he,inv_smul_smul₀ hc])
    exact one_ne_zero (congrArg Prod.snd h : (1:ℂ) = 0)

theorem frames (hp : p ∈ D.source) (hr : F.A (D.L p) ≠ 0) :
    ∀ᶠ z in 𝓝 p.2, LineFrame (tangentLine F (D.leaf p.1 z)) (D.leaf p.1 z)
      (deriv (D.leaf p.1) z) := by
  have h : Tendsto (fun z => (p.1,z)) (𝓝 p.2) (𝓝 p) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk tendsto_id
  have hr' := (F.diff.continuous.continuousAt.comp (D.hol _ hp).continuousAt).eventually_ne hr
  filter_upwards [h (D.openS.mem_nhds hp),h.eventually hr'] with z hz he
  exact D.frame (p := (p.1,z)) hz he

end RealBox

theorem GenericCenter.contact_frame (hc : GenericCenter F M v w u) (hx : x ≠ 0)
    (hm : point x ∈ M) (hr : F.A x ≠ 0) (hp : pairing F x v = 0) :
    LineFrame (tangentLine F x) x v := by
  obtain ⟨_,_,hf,_⟩ := regular_frame (F := F) hx hr
  refine ⟨hf.ne,hf.left,(tangentLine_apply _ _ _).trans hp,
    linearIndependent_fin2.mpr ⟨hc.nonzero,?_⟩⟩
  intro c he
  change c • v = x at he
  have hn : c ≠ 0 := fun hz => hx (by rw [← he,hz,zero_smul])
  rw [← he,point_smul hc.nonzero hn] at hm
  exact hc.outside hm

end Levi.ConePencil
