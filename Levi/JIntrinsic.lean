import Levi.Jouanolou
import Levi.JZero
import Levi.JVertex

/-!
# Exclusion for the homogeneous field without a foliation atlas

Only first-order arcs in a closed cone are required. Maximizing ratios
supplies a point of a coordinate line. If it is a vertex, viability for
the real polynomial field and a one-sided expansion give sector entry.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology

variable {d : ℕ} {S : Set Vec} {K : Set P}

/-- A closed complex cone with the prescribed first-order directions,
disjoint from the radial locus away from zero, has no nonzero vectors. -/
theorem Trapped.only_zero (hs : Trapped d S) (hd : 2 ≤ d) {x : Vec} (hx : x ∈ S) :
    x = 0 := by
  by_contra hn
  obtain ⟨T,hT,hcase⟩ := hs.line_or_vertex hx hn
  rcases hcase with hv | ⟨v,hv,hx,hy,hz⟩
  · obtain ⟨r,θ,hr,ha,hw⟩ := vertex_entry hd hT hv
    exact hT.sector_impossible hd hr ha hw
  · exact no_line_trapped hd hT hv hx hy hz

/-- The pointwise condition on the punctured cone. Neither an atlas nor
a flow, differentiable structure on K, or minimality of K is required. -/
def HasDirections (d : ℕ) (K : Set P) : Prop :=
  ∀ v ∈ cone K, ∀ a : ℂ, ∃ u : ℂ → Vec, u 0 = v ∧ HasDerivAt u (a • J d v) 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), u z ∈ cone K

theorem has_singularity (hd : 2 ≤ d) (hK : IsClosed K) (hne : K.Nonempty)
    (ht : HasDirections d K) : ∃ v ∈ cone K, (form d).A v = 0 := by
  by_contra hno
  have hT : Trapped d (fullCone K) := by
    refine ⟨cone_closed hK,?_,?_,?_⟩
    · rintro v (he|hv) c
      · subst v; exact Or.inl (smul_zero _)
      by_cases hz : c = 0
      · subst c; exact Or.inl (zero_smul _ _)
      exact Or.inr (cone_smul hv hz)
    · intro v hmem hv a he
      exact hno ⟨_,Or.resolve_left hmem hv,zero_of_radial he⟩
    · intro v hmem hv a
      obtain ⟨u,hu,hu',ht'⟩ := ht v (Or.resolve_left hmem hv) a
      exact ⟨u,hu,hu',ht'.mono fun _ hy => Or.inr hy⟩
  obtain ⟨x,hx⟩ := cone_nonempty hne
  exact hx.choose (hT.only_zero hd (Or.inr hx))

end Levi.CP2.Jouanolou
