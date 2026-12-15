import Levi.NoEquation
import Levi.CompactCurve
import Levi.EntireZero

/-!
# Projective zero loci and regular leaf closures

All the closed sets below descend to the quotient. No choice of global
projective representative is used in testing their membership.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {d q : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

theorem Presents.singular (h : Presents F B) : B.atlas.singular.Nonempty := by
  obtain ⟨v,hv,he⟩ := Levi.EntireZero.singular F.A F.entire F.hom F.radial
  exact ⟨CP2.mk v hv, fun hr => (h.regular v hv).mp hr he⟩

/-- Homogeneous equations, with values in a complex vector space. -/
def zeros {V : Type*} [Zero V] (f : Vec → V) : Set P :=
  {p | ∃ v, ∃ hv : v ≠ 0, mk v hv = p ∧ f v = 0}

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : Vec → V}

theorem mem_zeros (hom : ∀ (c : ℂ) v, f (c • v) = c ^ q • f v)
    {v : Vec} (hv : v ≠ 0) : mk v hv ∈ zeros f ↔ f v = 0 := by
  constructor
  · rintro ⟨w,hw,he,hz⟩
    obtain ⟨c,_,rfl⟩ := (mk_eq_iff hw hv).mp he
    rw [hom,hz,smul_zero]
  · exact fun h => ⟨v,hv,rfl,h⟩

theorem zeros_closed (hf : Continuous f) (hom : ∀ (c : ℂ) v, f (c • v) = c ^ q • f v) :
    IsClosed (zeros f) := by
  apply project_quotient.isClosed_preimage.mp
  have he : project ⁻¹' zeros f = {v : {v : Vec // v ≠ 0} | f v.val = 0} :=
    Set.ext fun v => mem_zeros hom v.property
  rw [he]
  exact isClosed_eq (hf.comp continuous_subtype_val) continuous_const
end General

theorem mem_zero_scalar {g : Vec → ℂ} (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    {v : Vec} (hv : v ≠ 0) : mk v hv ∈ zeros g ↔ g v = 0 :=
  mem_zeros hom hv

theorem Presents.meets (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    (K ∩ zeros g).Nonempty := by
  obtain ⟨v,hv,hp,hz⟩ := (h.discs hK).meets hK.nonempty hK.compact g hg hom
  exact ⟨_,hp,v,hv,rfl,hz⟩

theorem Presents.restrict_zeros (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (sat : B.atlas.Saturated (zeros g)) :
    B.atlas.RegularCompact (K ∩ zeros g) :=
  ⟨h.meets hK hg hom, hK.compact.inter_right (zeros_closed hg.continuous hom),
    fun _ hp => hK.regular hp.1, fun _ _ hp hy => ⟨hK.saturated hp.1 hy, sat hp.2 hy⟩⟩

/-- At a critical zero an invariant equation cannot serve as a
smooth local defining equation. This is a necessary condition in all degrees. -/
theorem Presents.invariant_critical (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hn : ∃ v, g v ≠ 0) (sat : B.atlas.Saturated (zeros g)) :
    ∃ v ∈ cone K, g v = 0 ∧ grad g v = 0 := by
  have hk := h.restrict_zeros hK hg hom sat
  obtain ⟨v,⟨hv,hp,hz⟩,hd⟩ := h.critical hk g (Levi.EntirePolynomial.analyticAt _ hg hom)
    hom (by rintro w ⟨hw,_,he⟩; exact (mem_zero_scalar hom hw).mp he) hn
  exact ⟨v,⟨hv,hp⟩,(mem_zero_scalar hom hv).mp hz,hd⟩

/-- A projective curve contained in the invariant locus and smooth at
regular points of the foliation already suffices, in any degree. -/
theorem Presents.closure_of_regular_curve (h : Presents F B)
    {g : Vec → ℂ} (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hn : ∃ v, g v ≠ 0) (sat : B.atlas.Saturated (zeros g))
    (hs : ∀ v, v ≠ 0 → g v = 0 → F.A v ≠ 0 → grad g v ≠ 0) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  apply B.atlas.no_exceptional_iff.mp
  intro S hS
  obtain ⟨v,⟨hv,hp⟩,hz,hd⟩ := h.invariant_critical hS.toRegularCompact hg hom hn sat
  exact hs v hv hz ((h.regular v hv).mp (hS.regular hp)) hd

/-- The simultaneous zero locus has a simple quotient description. -/
theorem critical_locus {g : Vec → ℂ} (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    {p : P | ∃ v, ∃ hv : v ≠ 0, mk v hv = p ∧ g v = 0 ∧ grad g v = 0} =
      zeros g ∩ zeros (grad g) := by
  ext p
  constructor
  · rintro ⟨v,hv,rfl,hz,hd⟩
    exact ⟨⟨v,hv,rfl,hz⟩,⟨v,hv,rfl,hd⟩⟩
  · rintro ⟨⟨v,hv,rfl,hz⟩,hd⟩
    exact ⟨v,hv,rfl,hz,(mem_zeros (grad_hom ha hom) hv).mp hd⟩

/-- Minimality propagates a single common zero once the critical locus
is known to be saturated. -/
theorem Presents.all_critical (h : Presents F B) (hK : B.atlas.Exceptional K)
    {g : Vec → ℂ} (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hn : ∃ v, g v ≠ 0) (hz : ∀ v ∈ cone K, g v = 0)
    (hsat : B.atlas.Saturated (zeros g ∩ zeros (grad g))) :
    ∀ v ∈ cone K, grad g v = 0 := by
  obtain ⟨v,hv,hd⟩ := h.critical hK.toRegularCompact g ha hom hz hn
  have he := hz v hv
  obtain ⟨hnz,hp⟩ := hv
  have hc : IsClosed (zeros g ∩ zeros (grad g)) :=
    (zeros_closed (f := g) (continuous_iff_continuousAt.mpr (fun x => (ha x).continuousAt)) hom).inter
      (zeros_closed (grad_diff ha).continuous (grad_hom ha hom))
  have hk : B.atlas.RegularCompact (K ∩ (zeros g ∩ zeros (grad g))) :=
    ⟨⟨_,hp,⟨v,hnz,rfl,he⟩,⟨v,hnz,rfl,hd⟩⟩,hK.compact.inter_right hc,
      fun _ hw => hK.regular hw.1,fun _ _ hw hm => ⟨hK.saturated hw.1 hm,hsat hw.2 hm⟩⟩
  rintro w ⟨hw, hwK⟩
  exact (mem_zeros (grad_hom ha hom) hw).mp ((hK.minimal hk inter_subset_left hwK).2.2)

end Levi.CP2
