import Levi.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A section of a covering of the projective plane

Lift each affine parametrization through the covering, choosing a common
lift at [1:1:1]. Pairwise chart intersections are connected, so uniqueness
on these intersections gives a global continuous section.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology

private theorem chart_overlap (i j : Fin 3) :
    IsPreconnected ((chart i).source ∩ (chart j).source) := by
  let D := {x : ℂ × ℂ | rep i x j ≠ 0}
  have hne : IsPreconnected ({0}ᶜ : Set ℂ) :=
    by
      have he : Complex.exp '' univ = ({0}ᶜ : Set ℂ) := by
        ext z
        constructor
        · rintro ⟨w,_,rfl⟩
          exact Complex.exp_ne_zero _
        · exact fun hz => ⟨Complex.log z,trivial,Complex.exp_log hz⟩
      rw [← he]
      exact isPreconnected_univ.image _ Complex.continuous_exp.continuousOn
  have hc : IsPreconnected D := by
    by_cases h : j = i
    · simpa [D,h] using (isPreconnected_univ (α := ℂ × ℂ))
    by_cases h' : j = i+1
    · have he : D = ({0}ᶜ : Set ℂ) ×ˢ univ := by ext; simp [D,h']
      rw [he]
      exact hne.prod isPreconnected_univ
    have he : D = univ ×ˢ ({0}ᶜ : Set ℂ) := by ext; simp [D,rep,h,h']
    rw [he]
    exact isPreconnected_univ.prod hne
  have he : (chart i).symm '' D = (chart i).source ∩ (chart j).source := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(chart i).map_target (by trivial),(chart_mem_iff (rep_ne i x)).mpr hx⟩
    · rintro ⟨hi,hj⟩
      refine ⟨chart i p,?_,(chart i).left_inv hi⟩
      apply (chart_mem_iff (i := j) (rep_ne i (chart i p))).mp
      change (chart i).symm (chart i p) ∈ _
      rwa [(chart i).left_inv hi]
  rw [← he]
  exact hc.image _ ((chart i).continuousOn_symm.mono (subset_univ _))

/-- Any covering with a nonempty fiber at the common affine base point
has a section. -/
theorem covering_section {E : Type*} [TopologicalSpace E] {π : E → P}
    (hπ : IsCoveringMap π) (h : Function.Surjective π) :
    ∃ s : P → E, Continuous s ∧ ∀ p, π (s p) = p := by
  let p₀ := mk (fun _ => (1:ℂ)) (nonzero_of_coord (i := 0) one_ne_zero)
  have hm (i : Fin 3) : p₀ ∈ (chart i).source := (chart_mem_iff _).mpr one_ne_zero
  obtain ⟨e,he⟩ := h p₀
  have hl (i : Fin 3) : ∃ s : P → E, ContinuousOn s (chart i).source ∧ s p₀ = e ∧
      ∀ p ∈ (chart i).source, π (s p) = p := by
    let f : C(ℂ × ℂ,P) := ⟨(chart i).symm,continuous_iff_continuousAt.mpr
      fun _ => (chart i).continuousAt_symm (by trivial)⟩
    obtain ⟨L,⟨hb,hs⟩,_⟩ := hπ.existsUnique_continuousMap_lifts f (chart i p₀) e
      (he.trans ((chart i).left_inv (hm i)).symm)
    exact ⟨L ∘ chart i,L.continuous.comp_continuousOn (chart i).continuousOn,hb,
      fun p hp => (congrFun hs (chart i p)).trans ((chart i).left_inv hp)⟩
  choose s hs hb hl' using hl
  choose i hi using chart_cover
  let L (p : P) := s (i p) p
  have hg (j : Fin 3) : EqOn L (s j) (chart j).source := by
    intro p hp
    exact hπ.eqOn_of_comp_eqOn (chart_overlap (i p) j)
      ((hs _).mono inter_subset_left) ((hs _).mono inter_subset_right)
      (fun q hq => (hl' _ q hq.1).trans (hl' _ q hq.2).symm)
      ⟨hm _,hm _⟩ ((hb _).trans (hb _).symm) ⟨hi p,hp⟩
  refine ⟨L,continuous_iff_continuousAt.mpr ?_,fun p => hl' _ p (hi p)⟩
  intro p
  exact ((hs _).congr (hg (i p))).continuousAt ((chart _).open_source.mem_nhds (hi p))

end Levi.CP2
