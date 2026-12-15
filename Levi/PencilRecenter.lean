import Levi.PencilContactLocus
import Levi.PencilGeneric

/-!
# Transporting the real contact set into the pencil chart

The linear change of homogeneous coordinates acts continuously on CP².
We verify continuity on the unit sphere and descend by the quotient map,
without any continuity assumption on the chosen homogeneous representative.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}

/-- Projectivization, used only for injective linear maps. -/
def projectiveAction (L : Vec →L[ℂ] Vec) (x : P) : P :=
  point (L (ConeMetric.liftP x))

theorem projectiveAction_point {L : Vec →L[ℂ] Vec} (hi : Function.Injective L)
    {x : Vec} (hx : x ≠ 0) : projectiveAction L (point x) = point (L x) := by
  obtain ⟨c,hc,he⟩ := ConeMetric.liftP_smul hx
  have hn : L x ≠ 0 := fun h => hx (hi (h.trans (map_zero _).symm))
  rw [projectiveAction,he,map_smul,point_smul hn hc]

theorem continuous_projectiveAction {L : Vec →L[ℂ] Vec} (hi : Function.Injective L) :
    Continuous (projectiveAction L) := by
  have hq := continuous_unit.isClosedMap.isQuotientMap continuous_unit unit_surjective
  rw [hq.continuous_iff]
  have he : projectiveAction L ∘ unit =
      fun t : Metric.sphere (0 : Vec) 1 => point (L t.val) := by
    funext t
    have hn := sphere_ne t.property
    rw [Function.comp_apply,show unit t = point t.val from (point_eq hn).symm,
      projectiveAction_point hi hn]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : L t.val ≠ 0 := fun h => sphere_ne t.property (hi (h.trans (map_zero _).symm))
  exact (continuousAt_point hn).comp (f := fun s : Metric.sphere (0 : Vec) 1 => L s.val)
    (L.continuous.comp continuous_subtype_val).continuousAt

/-- The real projective set in homogeneous coordinates [w : u : v]. -/
def recenter (K : Set P) (v w u : Vec) : Set P :=
  projectiveAction (centeredMap v w u) ⁻¹' K

theorem NormalizedCenter.mem_recenter (h : NormalizedCenter F v w u)
    {x : Vec} (hx : x ≠ 0) :
    point x ∈ recenter K v w u ↔ point (centeredMap v w u x) ∈ K := by
  rw [recenter,mem_preimage,projectiveAction_point h.invertible.1 hx]

theorem NormalizedCenter.compact_recenter (h : NormalizedCenter F v w u) (hk : IsCompact K) :
    IsCompact (recenter K v w u) :=
  (hk.isClosed.preimage (continuous_projectiveAction h.invertible.1)).isCompact

/-- Transversality on the distinguished member supplies the missing
compactness condition for the real contact locus. -/
theorem GenericCenter.geometry (h : GenericCenter F K v w u)
    (ht : TangentTransverse F K v) (hk : IsCompact K)
    (hs : ∀ p ∈ contactLocus (centeredForm F v w u) (recenter K v w u),
      fderiv ℂ (fun a : ℂ × ℂ => (centeredForm F v w u).A ![a.1,1,a.2] 2) p (0,1) ≠ 0)
    (hr : ∀ p ∈ contactLocus (centeredForm F v w u) (recenter K v w u),
      RealStraightening (centeredForm F v w u) (recenter K v w u) p) :
    ContactGeometry (centeredForm F v w u) (recenter K v w u) := by
  refine ⟨h.normalized.compact_recenter hk,?_,?_,hs,hr⟩
  · rw [h.normalized.mem_recenter (nonzero_of_coord (i := 2) one_ne_zero)]
    simpa [centeredMap_apply] using h.outside
  · intro z hz
    exact h.avoids_finite ht z ((h.normalized.mem_recenter
      (nonzero_of_coord (i := 0) one_ne_zero)).mp hz)

/-- The derivative in the vertical affine variable is the homogeneous
first jet in the direction of the center, paired with that direction. -/
theorem centered_affine_jet (F : Form d) (v w u : Vec) (p : ℂ × ℂ) :
    fderiv ℂ (fun a : ℂ × ℂ => (centeredForm F v w u).A ![a.1,1,a.2] 2) p (0,1) =
      firstJet F (centeredMap v w u ![p.1,1,p.2]) v v := by
  let B := fun a : ℂ × ℂ => (centeredForm F v w u).A ![a.1,1,a.2] 2
  let x := p.1 • w + u
  have he : (fun t => B (p.1,t)) = contact F x v := by
    funext t
    change pairing F (centeredMap v w u ![p.1,1,t]) v = pairing F (t • v + x) v
    simp [centeredMap_apply,x,add_comm]
  have hb : DifferentiableAt ℂ B (p.1,p.2) := affine_diff (centeredForm F v w u) _ 2
  have hd : HasDerivAt (fun t => B (p.1,t)) (fderiv ℂ B p (0,1)) p.2 :=
    hb.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  rw [he] at hd
  have hx : p.2 • v + x = centeredMap v w u ![p.1,1,p.2] := by
    simp [centeredMap_apply,x,add_comm]
  exact hd.deriv.symm.trans ((contact_deriv F x v p.2).trans (by rw [hx]))

/-- Avoiding the tangent lines of inflections on the real set makes
all real contacts simple, even on fibers with other multiple roots. -/
theorem NormalizedCenter.simple_of_jet (h : NormalizedCenter F v w u)
    (hs : ∀ x : Vec, x ≠ 0 → point x ∈ K → pairing F x v = 0 → firstJet F x v v ≠ 0)
    (p : ℂ × ℂ) (hp : p ∈ contactLocus (centeredForm F v w u) (recenter K v w u)) :
    fderiv ℂ (fun a : ℂ × ℂ => (centeredForm F v w u).A ![a.1,1,a.2] 2) p (0,1) ≠ 0 := by
  have hn : (![p.1,1,p.2] : Vec) ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
  rw [centered_affine_jet]
  exact hs _ (fun he => hn (h.invertible.1 (he.trans (map_zero _).symm)))
    ((h.mem_recenter hn).mp hp.1) hp.2

end Levi.ConePencil
