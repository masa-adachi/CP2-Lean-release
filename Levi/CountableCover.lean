import Levi.BaireDisc
import Levi.DiscDensity
import Levi.TypicalPlaque

/-!
# A countable family of real algebraic equations

At every point of an exceptional minimal set or a smooth Levi-flat,
even a relatively open neighbourhood
cannot be covered by countably many such equations. The degrees may vary.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial

structure RealEquation where
  q : ℕ
  G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ
  hom : ∀ (c : ℂ) (x y : Vec), eval (Sum.elim (c • x) y) G =
    c ^ (q+1) * eval (Sum.elim x y) G
  real : ∀ x : Vec, (eval (Sum.elim x (star x)) G).im = 0
  ne : G ≠ 0

def CountableRealCover (K : Set P) : Prop :=
  ∃ E : ℕ → RealEquation, ∀ x ∈ cone K, ∃ i, eval (Sum.elim x (star x)) (E i).G = 0

variable {K L U : Set P} {p : P} {I : Type*} {B : Boxes P I} {d : ℕ} {F : Form d}

theorem CountableRealCover.mono (h : CountableRealCover K) (hs : L ⊆ K) :
    CountableRealCover L := by
  obtain ⟨E,he⟩ := h
  exact ⟨E,fun x hx => he x ⟨hx.1,hs hx.2⟩⟩

theorem no_cover_at_germ {v : ℂ → Vec} (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (he : point (v 0) = p) (hin : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K)
    (hd : ∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
      (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
      (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0)
    (hu : U ∈ 𝓝 p) : ¬ CountableRealCover (K ∩ U) := by
  rintro ⟨E,hc⟩
  have ht : Tendsto (fun z => point (v z)) (𝓝 0) (𝓝 p) :=
    he ▸ (continuousAt_point hv).tendsto.comp ha.continuousAt.tendsto
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ i, eval (Sum.elim (v z) (star (v z))) (E i).G = 0 := by
    filter_upwards [hin,ht hu] with z hz hzu
    apply hc
    obtain ⟨hn,hk⟩ := hz
    refine ⟨hn,hk,?_⟩
    change point (v z) ∈ U at hzu
    rwa [point_eq hn] at hzu
  obtain ⟨i,hi⟩ := baire_disc v ha (fun j => (E j).G) hs
  exact (E i).ne (real_dense_germ ha hd _ _ (E i).hom (E i).real hi)

/-- The complement of the algebraic plaque locus is relatively dense. -/
theorem SmoothLeviFlat.nonalgebraic_dense (h : SmoothLeviFlat K) :
    K ⊆ closure (K \ algebraicPart K) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V ho hm
  by_cases he : (algebraicPart K).Nonempty
  · obtain ⟨n,f,hf,hom,⟨w,hw⟩,heq⟩ := h.algebraic_part_eq he
    by_contra hno
    apply hw
    apply h.dense_open ho ⟨x,hx,hm⟩ n f hf hom _ w
    rintro v ⟨hv,hk,hu⟩
    have ha : CP2.mk v hv ∈ algebraicPart K := by_contra (fun ha => hno ⟨_,hu,hk,ha⟩)
    rw [heq] at ha
    exact SmoothCore.zero v ⟨hv,ha⟩
  · exact ⟨x,hm,hx,fun hh => he ⟨x,hh⟩⟩

theorem SmoothLeviFlat.no_countable_cover_at (h : SmoothLeviFlat K)
    (hp : p ∈ K) (hu : U ∈ 𝓝 p) : ¬ CountableRealCover (K ∩ U) := by
  obtain ⟨V,hs,ho,hm⟩ := mem_nhds_iff.mp hu
  obtain ⟨y,hy,hp'⟩ := mem_closure_iff.mp (h.nonalgebraic_dense hp) V ho hm
  obtain ⟨v,ha,hv,he,hin,hd⟩ := h.typical_plaque_at hp'
  exact no_cover_at_germ ha hv he hin hd (mem_of_superset (ho.mem_nhds hy) hs)

theorem SmoothLeviFlat.no_countable_cover (h : SmoothLeviFlat K) : ¬ CountableRealCover K := by
  obtain ⟨p,hp⟩ := h.nonempty
  simpa only [inter_univ] using h.no_countable_cover_at hp (U := univ) univ_mem

theorem Presents.no_countable_cover_at (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hp : p ∈ K) (hu : U ∈ 𝓝 p) : ¬ CountableRealCover (K ∩ U) := by
  obtain ⟨v,ha,hv,he,hin,hd⟩ := h.typical_plaque_at hK hp
  exact no_cover_at_germ ha hv he hin hd hu

theorem Presents.no_countable_cover (h : Presents F B) (hK : B.atlas.RegularCompact K) :
    ¬ CountableRealCover K := by
  obtain ⟨S,hs,hS⟩ := B.atlas.exists_exceptional hK
  obtain ⟨p,hp⟩ := hS.nonempty
  exact fun hc => h.no_countable_cover_at hS hp (U := univ) univ_mem
    (hc.mono (fun _ hx => hs hx.1))

theorem Presents.closure_of_countable_cover (h : Presents F B) (hp : B.atlas.regular p)
    (hc : CountableRealCover (closure (B.atlas.leaf p))) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  by_contra he
  exact h.no_countable_cover (B.atlas.regular_compact_of_leaf hp he) hc

end Levi.CP2
