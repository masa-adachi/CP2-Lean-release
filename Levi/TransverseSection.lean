import Levi.SmoothSection
import Levi.RealAlgebraic

/-!
# Transverse projections with at most one exceptional irreducible curve

A curve containing no plaque germ meets every nearby plaque at a local
intersection. Two relatively prime curves cannot both contain plaque
germs of a compact smooth Levi-flat, by the projective intersection
theorem applied to their closed plaque loci.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MvPolynomial

variable {K : Set P} {p : P} {q n : ℕ} {g : Vec → ℂ}
    {G H : MvPolynomial (Fin 3) ℂ}

/-- The image of each local section under the real transverse coordinate
contains a neighborhood of the coordinate of the given point. This does
not require transversality of tangent spaces. -/
def ProjectsAcrossPlaques (K : Set P) (g : Vec → ℂ) : Prop :=
  ∀ p ∈ K ∩ zeros g, ∀ S : SmoothPatch K p, ∀ U ∈ 𝓝 p,
    (fun y => (S.e.symm y).2.1) '' ((K ∩ zeros g) ∩ (U ∩ S.e.target)) ∈ 𝓝 (0 : ℝ)

/-- For failure of transverse projection, the equation must already hold
on a central plaque, so the closed plaque locus is nonempty. -/
theorem core_of_projection_failure (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hf : ¬ ProjectsAcrossPlaques K g) : (SmoothCore K g).Nonempty := by
  by_contra hn
  apply hf
  intro x hx S U hu
  rcases S.section_dichotomy hg hom hx.2 hu with hs|ht
  · obtain ⟨v,_,he⟩ := S.lift_slice
    exfalso
    apply hn
    refine ⟨x,S.core_of_slice hom he ?_⟩
    filter_upwards [he,hs] with z hz hzero
    obtain ⟨hv,hi⟩ := hz
    exact (mem_zero_scalar hom hv).mp (hi.symm ▸ hzero)
  · filter_upwards [ht] with t ht'
    obtain ⟨y,⟨hy,hy'⟩,he,ht''⟩ := ht'
    exact ⟨y,⟨hy,hy',he⟩,ht''⟩

theorem SmoothLeviFlat.common_factor_of_cores (h : SmoothLeviFlat K)
    (hm : ∀ (c : ℂ) w, eval (c • w) G = c ^ q * eval w G)
    (hn : ∀ (c : ℂ) w, eval (c • w) H = c ^ n * eval w H)
    (hg : (SmoothCore K (fun v => eval v G)).Nonempty)
    (hh : (SmoothCore K (fun v => eval v H)).Nonempty) :
    ¬ IsRelPrime G H := by
  let f := fun v : Vec => eval v G
  let k := fun v : Vec => eval v H
  have df : Differentiable ℂ f := fun v => (EntirePolynomial.eval_analyticAt G v).differentiableAt
  have dk : Differentiable ℂ k := fun v => (EntirePolynomial.eval_analyticAt H v).differentiableAt
  let T := SmoothCore K f ∩ SmoothCore K k
  have hT : T.Nonempty := (h.core_discs df hm).intersects (h.core_discs dk hn)
    hg hh (h.core_closed df hm).isCompact (h.core_closed dk hn).isCompact
  have hd : HasDiscs T := h.discs.restrict (fun _ ht => ht.1.1)
    ((h.core_retains df hm).inter (h.core_retains dk hn))
  intro hc
  apply hd.infinite hT
  apply finite_common_zeros hc
  · rintro v ⟨hv,hy,_⟩
    exact h.core_zero df hm v ⟨hv,hy⟩
  · rintro v ⟨hv,_,hy⟩
    exact h.core_zero dk hn v ⟨hv,hy⟩

/-- For relatively prime equations at least one section projects across
plaques at every point in every chart. Neither equation has to be reduced. -/
theorem SmoothLeviFlat.projects_of_coprime (h : SmoothLeviFlat K)
    (hm : ∀ (c : ℂ) w, eval (c • w) G = c ^ q * eval w G)
    (hn : ∀ (c : ℂ) w, eval (c • w) H = c ^ n * eval w H)
    (hc : IsRelPrime G H) :
    ProjectsAcrossPlaques K (fun v => eval v G) ∨ ProjectsAcrossPlaques K (fun v => eval v H) := by
  by_contra! he
  have df : Differentiable ℂ (fun v => eval v G) :=
    fun v => (EntirePolynomial.eval_analyticAt G v).differentiableAt
  have dk : Differentiable ℂ (fun v => eval v H) :=
    fun v => (EntirePolynomial.eval_analyticAt H v).differentiableAt
  exact h.common_factor_of_cores hm hn (core_of_projection_failure df hm he.1)
    (core_of_projection_failure dk hn he.2) hc

/-- At most one irreducible projective curve can fail the projection
property, up to association of its homogeneous equation. -/
theorem SmoothLeviFlat.projection_exception_unique (h : SmoothLeviFlat K)
    (hm : ∀ (c : ℂ) w, eval (c • w) G = c ^ q * eval w G)
    (hn : ∀ (c : ℂ) w, eval (c • w) H = c ^ n * eval w H)
    (hg : Irreducible G) (hh : Irreducible H)
    (hf : ¬ ProjectsAcrossPlaques K (fun v => eval v G))
    (hk : ¬ ProjectsAcrossPlaques K (fun v => eval v H)) : Associated G H :=
  hg.associated_of_dvd hh (hg.dvd_or_isRelPrime.resolve_right
    fun hc => hk ((h.projects_of_coprime hm hn hc).resolve_left hf))

end Levi.CP2
