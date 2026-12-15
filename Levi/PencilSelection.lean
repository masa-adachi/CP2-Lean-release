import Levi.PencilRealBoxes
import Levi.PencilPlaque

/-!
# A single center satisfying the real and complex conditions

First discard all lines tangent at inflection points. We do this before
choosing the center, one real chart at a time. Countably many curves of
conormals suffice even if the inflection locus is singular. Finally the
generic value argument imposes the conditions on the distinguished line.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set MeasureTheory

variable {d : ℕ} {F : Form d} {M : Set P} {v w u x : Vec}

/-- Bad centers as detected on the target of a single chart. -/
def badCenters (F : Form d) (M W : Set P) : Set Vec :=
  {v | ∃ w u, GenericCenter F M v w u ∧ ∃ x, x ≠ 0 ∧ point x ∈ M ∧ point x ∈ W ∧
    pairing F x v = 0 ∧ firstJet F x v v = 0}

theorem RealBox.null (D : RealBox F M) (hn : ∀ L, ¬ F.Invariant L)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0) :
    volume (badCenters F M D.target) = 0 := by
  let S := {p ∈ D.source | point (D.L p) ∈ M}
  have hreg (p : ℂ × ℂ) (hp : p ∈ S) : F.A (D.L p) ≠ 0 :=
    hr _ (D.nonzero _ hp.1) (by rw [← point_eq]; exact hp.2)
  let f (p : ℂ × ℂ) := plaqueInflection F (D.leaf p.1) p.2
  have ha (p : ℂ × ℂ) (hp : p ∈ S) : AnalyticAt ℂ f p :=
    plaqueInflection_analytic F (D.hol p hp.1)
  have hz (p : ℂ × ℂ) (hp : p ∈ S) :
      ¬ ((fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun _ => 0) :=
    plaqueInflection_nonzero hn (D.leaf_analytic hp.1) (hreg p hp) (D.frames hp.1 (hreg p hp))
  have hL (p : ℂ × ℂ) (hp : p ∈ S) : AnalyticAt ℂ (F.A ∘ D.L) p :=
    AnalyticAt.pi (f := fun i q => F.A (D.L q) i) (fun i => (F.analytic i _).comp (D.hol _ hp.1))
  obtain ⟨C,hC,hγ,hcover⟩ := countable_zero_curves ha hz hL
  letI := hC.to_subtype
  apply measure_mono_null _ (countable_conormal_lines_null
    (S := fun _ : C => Icc 0 1) (γ := fun i => i.val)
    (fun i => ((hγ i i.property).differentiable le_rfl).differentiableOn))
  rintro v ⟨w,u,hc,x,hx,hm,ht,hp,hj⟩
  obtain ⟨p,hs,he⟩ := D.covers _ hm ht
  have hs' : p ∈ S := ⟨hs,he.symm ▸ hm⟩
  obtain ⟨c,_,hc'⟩ := (mk_eq_iff hx (D.nonzero p hs)).mp
    (by rw [← point_eq,← point_eq]; exact he.symm)
  have hpair : pairing F (D.L p) v = 0 := by rw [hc',pairing_hom,hp,mul_zero]
  have hjet : firstJet F (D.L p) v v = 0 := by rw [hc',firstJet_hom,hj,mul_zero]
  have hframe := hc.contact_frame (D.nonzero p hs) hs'.2 (hreg p hs') hpair
  have hf : f p = 0 := plaqueInflection_zero (x := D.leaf p.1) (a := p.2)
    (hreg p hs') (D.frame hs (hreg p hs')) hframe hjet
  obtain ⟨γ,hγ',t,ht',he'⟩ := hcover p hs' hf ((D.real p hs).mp hs'.2)
  refine ⟨⟨γ,hγ'⟩,t,ht',?_⟩
  change γ t ≠ 0 ∧ ∑ j, γ t j * v j = 0
  rw [he']
  exact ⟨hreg p hs',hpair⟩

def SimpleContacts (F : Form d) (M : Set P) (v : Vec) :=
  ∀ x : Vec, x ≠ 0 → point x ∈ M → pairing F x v = 0 → firstJet F x v v ≠ 0

/-- This choice works simultaneously for the entire real hypersurface. -/
theorem select_center (hred : F.Reduced) (hs : SmoothLeviFlat M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : F.Tangent M) (hboxes : RealBoxes F M) :
    ∃ v w u, GenericCenter F M v w u ∧ TangentTransverse F M v ∧ SimpleContacts F M v := by
  obtain ⟨_,_,h⟩ := F.hasPresentation
  have hM := h.smooth_regular_compact hs hr ht
  choose D hd using (fun p : M => hboxes p p.property)
  obtain ⟨s,hcover⟩ := hs.compact.elim_finite_subcover (fun p => (D p).target)
    (fun p => (D p).openT) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hd ⟨x,hx⟩⟩)
  have hz : volume (⋃ p : ↥s, badCenters F M (D p).target) = 0 :=
    measure_iUnion_null fun p => (D p).null (no_invariant_line h hM) hr
  obtain ⟨v,w,u,hc,ht',ha⟩ := exists_generic_off_null h hM hred hs hz
  refine ⟨v,w,u,hc,ht',?_⟩
  intro x hx hm hp hj
  obtain ⟨p,hp',hpt⟩ := mem_iUnion₂.mp (hcover hm)
  exact ha (mem_iUnion.mpr ⟨⟨p,hp'⟩,w,u,hc,x,hx,hm,hpt,hp,hj⟩)

end Levi.ConePencil
