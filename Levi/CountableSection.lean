import Levi.PerfectSection
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Countability tests for singularities in leaf closures

Baire category on a closed projective section turns perfectness into
uncountability. For an irreducible curve we may discard the finite locus
on which a suitable minor vanishes.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial

theorem perfect_uncountable {S : Set P} (hs : Perfect S) (hn : S.Nonempty) :
    ¬ S.Countable := by
  intro hc
  letI : Nonempty S := hn.to_subtype
  letI : Countable S := hc.to_subtype
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs.closed.isCompact
  have he : (⋃ x : S, ({x} : Set S)) = univ := by ext; simp
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_singleton) he
  have hxy : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨U,ho,hu⟩ := (isOpen_induced_iff (f := (Subtype.val : S → P))).mp
      (isOpen_interior (s := ({x} : Set S)))
  have hx : x.val ∈ U := show x ∈ (Subtype.val : S → P) ⁻¹' U from hu.symm ▸ hy
  obtain ⟨p,⟨hne,hp⟩,hpu⟩ := ((accPt_iff_frequently.mp (hs.acc _ x.property)).and_eventually
    (ho.mem_nhds hx)).exists
  apply hne
  have hm : (⟨p,hp⟩ : S) ∈ (Subtype.val : S → P) ⁻¹' U := hpu
  rw [hu] at hm
  exact congrArg Subtype.val (show (⟨p,hp⟩ : S) = x from Set.mem_singleton_iff.mp (interior_subset hm))

variable {I : Type*} {B : Boxes P I} {K : Set P} {p : P}
    {q d : ℕ} {F : Form d} {g : Vec → ℂ}

theorem Presents.uncountable_section (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    ¬ (K ∩ zeros g).Countable := by
  obtain ⟨hp,hi⟩ := h.perfect_section hK hg hom
  exact perfect_uncountable hp hi.nonempty

theorem Presents.closure_of_countable_section (h : Presents F B) (hp : B.atlas.regular p)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hc : (closure (B.atlas.leaf p) ∩ zeros g).Countable) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  by_contra hno
  obtain ⟨S,hs,hS⟩ := B.atlas.exists_exceptional (B.atlas.regular_compact_of_leaf hp hno)
  apply h.uncountable_section hS hg hom
  apply hc.mono
  exact fun _ hx => ⟨hs hx.1,hx.2⟩

theorem Presents.uncountable_transverse (h : Presents F B) (hK : B.atlas.Exceptional K)
    {G : MvPolynomial (Fin 3) ℂ} (hir : Irreducible G)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G) :
    ∃ i j : Fin 3, ¬ ((K ∩ zeros (fun v => eval v G)) \ zeros (fun v =>
      F.A v i * grad (fun u => eval u G) v j -
      F.A v j * grad (fun u => eval u G) v i)).Countable := by
  obtain ⟨i,j,hf⟩ := h.finite_tangencies hK hir hom
  have hd : Differentiable ℂ (fun v => eval v G) :=
    fun v => (Levi.EntirePolynomial.eval_analyticAt G v).differentiableAt
  refine ⟨i,j,fun hc => h.uncountable_section hK hd hom ((hc.union hf.countable).mono ?_)⟩
  intro x hx
  by_cases hy : x ∈ zeros (fun v => F.A v i * grad (fun u => eval u G) v j -
      F.A v j * grad (fun u => eval u G) v i)
  · exact Or.inr ⟨hx.2,hy⟩
  · exact Or.inl ⟨hx,hy⟩

end Levi.CP2
