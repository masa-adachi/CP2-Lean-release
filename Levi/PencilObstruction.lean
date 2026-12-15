import Levi.PencilEnergy
import Levi.PencilResidue
import Mathlib.Topology.DenseEmbedding

/-!
# The pencil obstruction

Remove the exceptional parameter from the base sphere and work in the
remaining affine plane. The coefficient is initially prescribed only on
the regular parameters. A limit from the regular set at each other point
suffices. We construct the continuous extension and use the sign of (9)
together with the pole calculated from (12). The proof uses no general
nonexistence theorem for foliations.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set

variable {B : ℂ → ℂ} {K : Set ℂ}

/-- Extension from the regular fibers. Values assigned to B on K itself
do not enter the construction. -/
theorem extend_coefficient (ht : Thin K) (hK : IsCompact K)
    (hp : ∀ z ∉ K, PositiveAt B z)
    (hl : ∀ z ∈ K, ∃ b, Tendsto B (𝓝[Kᶜ] z) (𝓝 b)) :
    ∃ G : ℂ → ℂ, Continuous G ∧ (∀ z ∉ K, PositiveAt G z) ∧
      G =ᶠ[cocompact ℂ] B := by
  have hd := ht.dense_compl
  let f : ↥(Kᶜ) → ℂ := fun u => B u
  let G := hd.extend f
  have hval (z : ℂ) : Tendsto (Subtype.val : ↥(Kᶜ) → ℂ)
      (comap Subtype.val (𝓝 z)) (𝓝[Kᶜ] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall fun t => t.property⟩
  have hagree (z : ℂ) (hz : z ∉ K) : G z = B z :=
    hd.extend_eq_of_tendsto ((hp z hz).1.continuousAt.tendsto.comp tendsto_comap)
  refine ⟨G, hd.continuous_extend ?_, ?_, ?_⟩
  · intro z
    by_cases h : z ∈ K
    · obtain ⟨b,hb⟩ := hl z h
      exact ⟨b,hb.comp (hval z)⟩
    exact ⟨B z, (hp z h).1.continuousAt.tendsto.comp tendsto_comap⟩
  · intro z hz
    have he : G =ᶠ[𝓝 z] B := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with t ht'
      exact hagree t ht'
    exact ⟨(hp z hz).1.congr_of_eventuallyEq he, by rw [dbar_congr he]; exact (hp z hz).2⟩
  · filter_upwards [hK.compl_mem_cocompact] with t ht'
    exact hagree t ht'

/-- The obstruction on the base sphere with one exceptional direction.
The chart A is centered at that direction and B is the coefficient in
the other chart. The chart change is needed only near infinity. -/
theorem pencil_obstruction {d : ℕ} {A : ℂ → ℂ} (E : ExceptionalChart d A)
    (transition : ∀ᶠ z in cocompact ℂ, B z = -A z⁻¹ / z^2)
    (ht : Thin K) (hK : IsCompact K)
    (regular : ∀ z ∉ K, Nonempty (Chamber B z))
    (limits : ∀ z ∈ K, ∃ b, Tendsto B (𝓝[Kᶜ] z) (𝓝 b)) : False := by
  have hp (z : ℂ) (hz : z ∉ K) : PositiveAt B z :=
    (regular z hz).elim fun H => H.positive
  obtain ⟨G,hG,hpos,he⟩ := extend_coefficient ht hK hp limits
  have hlim := inverse_chart_limit E.residue (he.trans transition)
  apply no_positive_residue hG ht hpos (a := ((d:ℝ) + 2)^2/2) (by positivity)
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using hlim

/-- Critical values in §8 and the finitely many other exceptional fibers. -/
def criticalSet {ι : Type*} (s : Set ℂ) (γ : ι → ℝ → ℂ) : Set ℂ :=
  s ∪ ⋃ i, γ i '' Icc 0 1

/-- The curve formulation permits self-intersections and simultaneous
contacts. The number of roots in each component is unrestricted. -/
theorem pencil_obstruction_of_arcs {d : ℕ} {A : ℂ → ℂ} (E : ExceptionalChart d A)
    (transition : ∀ᶠ z in cocompact ℂ, B z = -A z⁻¹ / z^2)
    {ι : Type*} [Fintype ι] {s : Set ℂ} (hs : s.Finite)
    {γ : ι → ℝ → ℂ} (hγ : ∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1))
    (regular : ∀ z ∉ criticalSet s γ, Nonempty (Chamber B z))
    (limits : ∀ z ∈ criticalSet s γ, ∃ b, Tendsto B (𝓝[(criticalSet s γ)ᶜ] z) (𝓝 b)) :
    False := by
  have hc : IsCompact (criticalSet s γ) :=
    hs.isCompact.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      (hγ i).continuousOn)
  exact pencil_obstruction E transition (Thin.of_arcs hs hγ) hc regular limits

end Levi.ConePencil
