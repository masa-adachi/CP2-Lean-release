import Levi

/-!
# Short applications in the projective plane
Run with lake env lean CP2Examples.lean. The two target propositions are
printed below so their quantifiers can be compared with the examples.
-/

open Levi.CP2 Levi.FlowBox Set Filter Topology MvPolynomial
#print Levi.CP2.SmoothNonexistence
#print Levi.CP2.MinimalSetConjecture

variable {I : Type} {d : ℕ} {F : Form d} {B : Boxes P I} {K : Set P}

/-- A smooth Levi-flat hypersurface cannot have even one real algebraic open piece. -/
example (m : ℕ) (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ)
    (hom : ∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) y) G =
      c ^ (m+1) * eval (Sum.elim x y) G)
    (hr : ∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0)
    (hn : G ≠ 0) {U : Set P} (ho : IsOpen U) (hne : (K ∩ U).Nonempty)
    (hz : ∀ x ∈ cone (K ∩ U), eval (Sum.elim x (star x)) G = 0) :
    ¬ SmoothLeviFlat K := by
  intro hk
  obtain ⟨p,hp,hu⟩ := hne
  apply hk.no_countable_cover_at hp (ho.mem_nhds hu)
  exact ⟨fun _ => ⟨m,G,hom,hr,hn⟩, fun x hx => ⟨0,hz x hx⟩⟩

/-- Either global hypothesis suffices, for every regular leaf. -/
example (h : Presents F B) (hc : d ≤ 1 ∨ HasInvariantCurve B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  rcases hc with hl | hi
  · exact h.leaf_closure_low_degree hl
  · exact h.closure_of_curve hi

/-- A direct obstruction for a given candidate minimal set. -/
example (h : Presents F B) (G : MvPolynomial (Fin 3) ℂ) (q : ℕ)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G)
    (hs : (K ∩ zeros (fun v => eval v G)).Countable) : ¬ B.atlas.Exceptional K := by
  intro hk
  have hd : Differentiable ℂ (fun v => eval v G) :=
    fun v => (Levi.EntirePolynomial.eval_analyticAt G v).differentiableAt
  exact h.uncountable_section hk hd hom hs

/-- A concrete model with the universal closure property. -/
example {p : P} (hp : Pencil.boxes.atlas.regular p) :
    Pencil.vertex ∈ closure (Pencil.boxes.atlas.leaf p) :=
  Pencil.vertex_mem_closure hp

#print axioms Levi.CP2.SmoothLeviFlat.no_countable_cover_at
#print axioms Levi.CP2.Presents.closure_of_curve
#print axioms Levi.CP2.Presents.leaf_closure_low_degree
#print axioms Levi.CP2.Presents.uncountable_section
#print axioms Levi.CP2.Pencil.vertex_mem_closure

open Jouanolou

/-- The cyclic quadratic field, without any flow-box data. -/
example (p : P) : ∃ ζ : ℂ, ζ ^ 7 = 1 ∧ singularPoint 2 ζ ∈ closure (orbit 2 p) := by
  simpa using orbit_root (d := 2) (by decide) p

/-- The very same set of points in a given system of flow boxes. -/
example {p : P} (hp : B.atlas.regular p) (h : Presents F B) : F.pathLeaf p = B.atlas.leaf p :=
  h.pathLeaf_eq hp

/-- Even after a linear pullback, the radius only depends on the degree. -/
example (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Form d, (∀ i, coefficientSize G i ≤ δ) →
      ∀ T : Vec ≃L[ℂ] Vec, (G.linearPullback T).HitsSingularities := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  exact ⟨δ,hδ,fun G hg T => ((h G hg).pullback T).path_closure⟩

/-- No smooth Levi-flat contained in the regular locus of a nearby tangent form. -/
example (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Form d, (∀ i, coefficientSize G i ≤ δ) →
      ∀ S, G.Tangent S → (∀ v ∈ cone S, G.A v ≠ 0) → ¬ SmoothLeviFlat S := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  refine ⟨δ,hδ,fun G hg S ht hr hk => ?_⟩
  obtain ⟨v,hv,hz⟩ := (h G hg).smooth_hit hk ht
  exact hr v hv hz

/-- A hyperplane section of any smooth Levi-flat must have dimension at least 1. -/
example (hk : SmoothLeviFlat K) (L : Vec →L[ℂ] ℂ) :
    1 ≤ dimH (K ∩ zeros L) := by
  apply hk.section_dimension (q := 0) L.differentiable
  intro c v
  simp

#print axioms Levi.CP2.Jouanolou.orbit_root
#print axioms Levi.CP2.Jouanolou.stable_path_closure
#print axioms Levi.CP2.Presents.pathLeaf_eq
#print axioms Levi.CP2.SmoothLeviFlat.section_dimension

/- Manuscript, §§2–8. Keep all the inputs visible. -/
section Draft
open Levi.CP2.Manuscript Levi.Transverse MeasureTheory
open scoped ENNReal

example (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ S ⊆ closure (B.atlas.leaf p), B.atlas.Witness S :=
  h.witness_of_leaf hp miss

example {U T V : Set ℂ} {p : ℂ} {D : ℝ}
    (ho : IsOpen (U \ T)) (hp : p ∈ T) (ha : p ∈ closure (T \ {p}))
    (he : interior T = ∅) (hb : U ⊆ Metric.ball p D) (hv : V ∈ 𝓝 p) (hs : V ⊆ U) :
    (∫⁻ z in V \ T, ENNReal.ofReal (diskDensity (U \ T) z ^ 2) ∂volume) = ∞ :=
  transverse_area ho hp ha he hb hv hs

example (h : B.atlas.Witness K) (A : AnalyticSteps B K ((d:ℝ) + 2)) : False :=
  (not_lt_of_ge (proposition_2_2_of_steps h A)) (by positivity)

example {L : P → P} (h : SmoothLeviFlat K) (A : Prepared K L) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ G, EqOn G L K ∧ ∀ x ∈ U, LineAt G x :=
  A.extend h.compact

example (construction : Construction) (coordinates : Preparation)
    (global : Globalization) : SmoothNonexistence :=
  theoremB_of_steps construction coordinates global

end Draft

section Glued
open MeasureTheory Levi.Reference Levi.CP2.Manuscript

/-- No background metric or disk uniformization is needed for this weight. -/
example (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧ ∃ W : P → ℝ,
      ContinuousOn W Kᶜ ∧ Tendsto W (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop ∧
      (∫⁻ y in Kᶜ, ENNReal.ofReal (W y) ∂fs) = ⊤ := by
  obtain ⟨K,hsub,hk,W,hc,_,ht,_,hm⟩ := h.weight_of_leaf hp miss
  exact ⟨K,hsub,hk,W,hc,ht,hm⟩

example (h : Presents F B) (hk : B.atlas.Witness K) {Δ : Operator}
    (D : Background B Δ) : Nonempty (Initial B K) :=
  D.exists_initial h hk (disk_lifting hk)

example (h : SmoothLeviFlat K) : ∃ L : P → P, Carries K L ∧
    ∃ view : ∀ p : K, GraphView K p, Nonempty (∀ p : K, SlopeFrame (view p) L) := by
  obtain ⟨L,hL,_,v,hv⟩ := h.framed
  exact ⟨L,hL,v,hv⟩

example (a : RemainingInputs) (ct : ContactInput) (g : Globalization) :
    SmoothNonexistence := theoremB_of_inputs a ct g
end Glued

section Progress
open Levi.CP2.Manuscript Levi.Transverse
open scoped ContDiff

example {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (x : ℂ) (hx : x ∈ Ω) :
    0 < diskDensity Ω x ∧
    ContDiffAt ℝ ∞ (fun z => Real.log (diskDensity Ω z)) x ∧
    planarLap (fun z => Real.log (diskDensity Ω z)) x = diskDensity Ω x ^ 2 :=
  log_density_of_bounded ho hb hx

example (hk : B.atlas.Witness K) : DiskLifting B K := disk_lifting hk

example (h : Presents F B) (hk : B.atlas.Witness K) {Δ N : Operator}
    (D : Background B Δ) {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (A : BoxPartition B K j χ)
    (H : ProjectiveSteps D N h hk A ((d : ℝ)+2)) : False :=
  (not_lt_of_ge (proposition_2_2 H)) (by positivity)

example (a : ProjectiveInputs) (hr : F.Reduced) (h : Presents F B)
    (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  theoremA_of_projective a F B hr h p hp

example (a : ProjectiveInputs) (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  theoremB_of_germs a ct mer flow

end Progress

/-- A consequence that needs none of the remaining geometric inputs. -/
example (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧
      ∃ W : P → ℝ, (∀ x ∈ Kᶜ, SmoothScalarAt W x) ∧ (∀ x, 1 ≤ W x) ∧
        Nonempty (MetricCutoffs K (fun x => Real.sqrt (W x))) := by
  obtain ⟨K,hs,hk,W,hd,hw,_,_,_,hc⟩ := h.smooth_weight_of_leaf hp miss
  exact ⟨K,hs,hk,W,hd,hw,hc⟩

section ProjectiveMetric
open Levi.Reference MeasureTheory Levi.Complement Levi.CP2.Manuscript

variable {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

example (f : P → ℝ) (hf : ∀ x, SmoothScalarAt f x) :
    (∫ x, ConeMetric.lap f x ∂fs) = 0 :=
  ConeMetric.fs_mean hf

example (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    let S := ConeMetric.initial h hk A
    ∃ u : P → ℝ, (∀ x ∈ Kᶜ, SmoothScalarAt u x) ∧
      (∃ C : ℝ, ∀ x ∈ Kᶜ, |u x| ≤ C) ∧
      (∀ x ∈ Kᶜ, ConeMetric.lap u x + S.Q x = S.E x * Real.exp (2*u x)) ∧
      IntegrableOn (fun x => (ConeMetric.grad u x)^2 + (1 + S.E x) * (u x)^2) Kᶜ fs ∧
      BoxEnergy B K (ConeMetric.plaques h K j χ u) := by
  obtain ⟨u,⟨hs,hb,he,hi⟩,hp⟩ := ConeMetric.corrected_energies h hk A
  exact ⟨u,hs,hb,fun x hx => sub_eq_zero.mp (he x hx),hi,hp⟩

example (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), ∃ S : Initial B K, ∃ u,
      Corrected S ConeMetric.lap ConeMetric.grad u := by
  obtain ⟨K,hK,hk,_,_,_,A,_,_,u,hu,_⟩ := h.fs_of_leaf hp miss
  exact ⟨K,hK,ConeMetric.initial h hk A,u,hu⟩

example (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    {u a b : P → ℝ} (hu : Corrected (ConeMetric.initial h hk A) ConeMetric.lap ConeMetric.grad u)
    (ha : ContinuousOn a Kᶜ) (hb : ContinuousOn b Kᶜ)
    (hl : LiftBounds B K (ConeMetric.plaques h K j χ u) a b) :
    Integrable (fun y : Domain K =>
      (1 + (ConeMetric.initial h hk A).E y.val) * a y.val ^ 2 + b y.val ^ 2) (vol K) :=
  ConeMetric.equation_6_6 h hk A hu ha hb hl

example (s : SectionSix) : MinimalSetConjecture := minimal_of_section_six s

example (s : SectionSix) (ct : LocalContactInput)
    (mer : MeromorphicInput) (flow : Straightening) : SmoothNonexistence :=
  theoremB_of_section_six s ct mer flow

end ProjectiveMetric

section TheoremA

example : MinimalSetConjecture := minimalSetConjecture

example (h : Presents F B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  Manuscript.theoremA F B h p hp

example (h : Presents F B) : ¬ B.atlas.RegularCompact K := h.noRegularCompact

example (F : Form d) : ∃ (ι : Type) (C : Boxes P ι), Presents F C :=
  F.hasPresentation

example (F : Form d) (p : P) :
    ∃ v : Vec, v ≠ 0 ∧ point v ∈ closure (F.pathLeaf p) ∧ F.A v = 0 :=
  Manuscript.theoremA_paths F p

example (hK : SmoothLeviFlat K) (ht : F.Tangent K) :
    ∃ v : Vec, ∃ hv : v ≠ 0, Levi.CP2.mk v hv ∈ K ∧ F.A v = 0 := by
  by_contra hn
  apply F.noSmoothTangent _ ht hK
  exact fun v hv hmem hz => hn ⟨v,hv,hmem,hz⟩

example (hs : SmoothLeviFlat K) : ¬ Extends K := hs.not_extends

example (ct : Manuscript.LocalContactInput) (mer : Manuscript.MeromorphicInput) :
    SmoothNonexistence := Manuscript.theoremB_of_contact_and_extension ct mer

end TheoremA

example (hc : Manuscript.CollarExtension) (he : Manuscript.OneSlopeExtension) :
    SmoothNonexistence := Manuscript.theoremB_of_collar_and_one_slope hc he

example (ct : Manuscript.LocalContactInput) (he : Manuscript.OneSlopeExtension) :
    SmoothNonexistence := Manuscript.theoremB_of_local_contact_and_one_slope ct he

/- Both original goals, and their versions in local charts. -/
example : MinimalSetConjecture ∧ SmoothNonexistence := both_conjectures
example : SmoothNonexistence := smoothNonexistence
example (M : Set P) : ¬ RealPlaqueLeviFlat M := noRealPlaqueLeviFlat M

example (hB : HolomorphicBoxes B) (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  Manuscript.theoremA_local B hB p hp

example (hB : HolomorphicBoxes B) (K : Set P) : ¬ B.atlas.Exceptional K :=
  hB.noExceptional K

example (hB : HolomorphicBoxes B) (K : Set P) : ¬ B.atlas.RegularCompact K :=
  hB.noRegularCompact K

example {U : Set P} {L : P → P} (hc : IsCompact K) (hn : K.Nonempty)
    (ho : IsOpen U) (hs : K ⊆ U) (hl : ∀ x ∈ U, LineAt L x) :
    ¬ TangentDiscs K L := noCompactTangentDiscs hc hn ho hs hl

namespace Levi.CP2.Examples
variable {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d}

/-- The new atlas definition applies to every old presentation. -/
theorem holomorphic_of_presents (h : Presents F B) : HolomorphicBoxes B :=
  h.holomorphicBoxes

/-- Test on the explicit pencil, deriving accumulation from the local atlas
statement and the computed singular set alone. -/
theorem pencil_application {p : P} (hp : Pencil.boxes.atlas.regular p) :
    Pencil.vertex ∈ closure (Pencil.boxes.atlas.leaf p) := by
  have h := Manuscript.theoremA_local Pencil.boxes
    (holomorphic_of_presents Pencil.presents) p hp
  rw [Pencil.singular] at h
  obtain ⟨_,hx,rfl⟩ := h
  exact hx

#print axioms pencil_application
end Levi.CP2.Examples

namespace Levi.CP2.Examples
open Levi.ConePencil

/-- An explicit local consequence of the pencil theorem. On some
regular plaque through a point of the given hypersurface there are
points of the complement arbitrarily close to that point. -/
theorem plaque_leaves_hypersurface {I : Type*} {d : ℕ} {F : Form d}
    {B : Boxes P I} {M : Set P}
    (hred : ∀ H, (∀ j, H ∣ F.coeff j) → IsUnit H) (hB : Presents F B)
    (hne : M.Nonempty) (hk : IsCompact M)
    (hr : ∀ p ∈ M, ∃ j, p ∈ (chart j).source ∧ ∃ r : ℂ × ℂ → ℝ,
      AnalyticAt ℝ r (chart j p) ∧ fderiv ℝ r (chart j p) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chart j p), (chart j).symm z ∈ M ↔ r z = 0) :
    ∃ i, ∃ p ∈ M, p ∈ (B.e i).source ∧ p ∈ closure (B.plaque i p \ M) := by
  by_contra h
  apply no_invariant_hypersurface hred hB ⟨hne,hk,hr⟩
  apply B.atlas.saturated_of_step
  rintro x y hx ⟨i,hi,hy,he⟩
  let W := (closure (B.plaque i x \ M))ᶜ
  have hcov : B.plaque i x ⊆ W ∪ Mᶜ := by
    rintro z ⟨hz,ht⟩
    by_cases hm : z ∈ M
    · left
      have heq : B.plaque i z = B.plaque i x := by unfold Boxes.plaque; rw [ht]
      exact fun hc => h ⟨i,z,hm,hz,heq.symm ▸ hc⟩
    exact Or.inr hm
  have hd : B.plaque i x ∩ (W ∩ Mᶜ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro z ⟨hz,hw,hm⟩
    exact hw (subset_closure (show z ∈ B.plaque i x \ M from ⟨hz,hm⟩))
  rcases isPreconnected_iff_subset_of_disjoint.mp (B.plaque_connected hi)
      W Mᶜ isClosed_closure.isOpen_compl hk.isClosed.isOpen_compl hcov hd with hl | hu
  · have hpl : y ∈ B.plaque i x := ⟨hy,he.symm⟩
    exact by_contra fun hn => hl hpl (subset_closure ⟨hpl,hn⟩)
  · exact (hu ⟨hi,rfl⟩ hx).elim

#print axioms plaque_leaves_hypersurface
end Levi.CP2.Examples
