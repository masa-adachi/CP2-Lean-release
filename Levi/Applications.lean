import Levi.Minimal
import Levi.Chern
import Levi.Barrier

/-!
# Conditional conclusions, Parts III–VI

Here s denotes a supplied real self-intersection number. No Chern class is
defined by its numerical sign. All hypotheses tying metric, connection and
topological data to geometry are explicit. In particular none of the theorems
construct the analytic input for an arbitrary foliation.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open Levi.Forms Levi.Chern Levi.Minimal

namespace Levi.Applications

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : ℝ}

/-- A family of metrics with two Stokes formulas and the collar estimates.
The scale is εₙ = tₙ⁴. The residual is computed from the actual coefficients. -/
structure Collar (μ : Measure Y) (s : ℝ) where
  J : ℕ → Y → Jet
  K : ℝ
  t : ℕ → ℝ
  nonneg : 0 ≤ K
  tendsto : Tendsto t atTop (𝓝 0)
  stokes : ∀ n, SmoothStokes μ s (J n)
  cutoff : ∀ n, Barrier.Cutoff μ (t n) K (fun y => (J n y).residual)

theorem Collar.nonpos [IsFiniteMeasure μ] (C : Collar μ s) : s ≤ 0 :=
  nonpos_by_approximation C.stokes (fun n => (Barrier.energy_estimate μ (C.cutoff n)).1)
    (Barrier.tendsto_energy μ C.nonneg C.tendsto C.cutoff)

/-- For a rank-one intersection form normalized by H²=1.
The inputs are the degree, the strictly positive pairing with H and the
normal-curvature pairing with a directed current. -/
theorem degree_obstruction [IsFiniteMeasure μ] {m h : ℝ}
    (hh : 0 < h) (hn : 0 < m*h) (hs : s = m^2) : ¬ Nonempty (Collar μ s) := by
  rintro ⟨C⟩
  have hm : m ≠ 0 := (pos_of_mul_pos_left hn hh.le).ne'
  have hs' := C.nonpos
  rw [hs] at hs'
  exact not_lt.mpr hs' (sq_pos_of_ne_zero hm)

/-- In a normalized rank-one intersection line an isotropic class cannot
pair positively with a Kähler class. -/
theorem isotropic_zero {a : ℝ} (q : a * a = 0) : a = 0 :=
  (mul_eq_zero.mp q).elim id id

/-- The displaced cycle represents twice the original homology class.
This lemma is applied *after* the geometric displacement has been justified. -/
theorem displaced_zero {a : ℝ} (hd : a * (2 * a) = 0) : a = 0 :=
  isotropic_zero (by linarith)

/-- The flat alternative in Part V. The scalar f models the squared norm
of the covariant derivative. Closedness when f vanishes and the cohomology
class of Ψ are the geometric inputs here. -/
theorem flat_impossible [TopologicalSpace Y] [μ.IsOpenPosMeasure]
    {f : Y → ℝ} (hc : Continuous f) (hi : Integrable f μ) (hn : 0 ≤ f)
    (hzero : (∫ y, f y ∂μ) = 0)
    (hclosed : (∀ y, f y = 0) → ∃ a k : ℝ, 0 < a*k ∧ a*a = 0) : False := by
  have hf (y : Y) : f y = 0 := by
    by_contra he
    exact (ne_of_gt (integral_pos_of_integrable_nonneg_nonzero hc hi hn he)) hzero
  obtain ⟨a, k, hp, hz⟩ := hclosed hf
  simp [isotropic_zero hz] at hp

section LeafClosure
variable {X I T : Type*} [TopologicalSpace X] [TopologicalSpace T]
  {F : Atlas X I T} {n : ℝ}

/-- Numeric data in the intersection line. No minimal-set or closure
condition is imposed on the foliation here. -/
structure RankOne (F : Atlas X I T) (n : ℝ) : Prop where
  normal : n ≠ 0
  bott : F.singular = ∅ → n^2 = 0
  leafPairing : ∀ x, F.CompactLeaf x → ∃ a : ℝ, 0 < a ∧ n*a = 0

theorem RankOne.singular (h : RankOne F n) : F.singular.Nonempty := by
  by_contra hn
  exact (sq_pos_of_ne_zero h.normal).ne' (h.bott (not_nonempty_iff_eq_empty.mp hn))

theorem RankOne.no_compact (h : RankOne F n) : F.NoCompactLeaf := by
  intro x hx
  obtain ⟨a, ha, he⟩ := h.leafPairing x hx
  exact mul_ne_zero h.normal ha.ne' he

variable [MeasurableSpace X]

/-- Complement measure on its own subtype. No values, equations or
convergence of the singular quantities are requested at deleted points. -/
abbrev outside (vol : Measure X) (K : Set X) : Measure ↥(Kᶜ : Set X) :=
  vol.comap (Subtype.val : ↥(Kᶜ : Set X) → X)

/-- The main missing analytic construction is exactly the production
of the data on the open complement. The restriction keeps K explicit,
even when K could have positive measure. -/
def SuppliesMetrics (F : Atlas X I T) (vol : Measure X) (s : ℝ) : Prop :=
  ∀ K, F.Witness K → Nonempty (Singular (outside vol K) s)

variable [T2Space X] [PreconnectedSpace X] {vol : Measure X}

theorem no_exceptional (num : RankOne F n) (geom : SuppliesMetrics F vol (n^2)) :
    ∀ K, ¬ F.Exceptional K := by
  intro K hK
  have wit := F.exceptional_witness num.singular num.no_compact hK
  obtain ⟨S⟩ := geom K wit
  exact not_lt.mpr S.nonpos (sq_pos_of_ne_zero num.normal)

theorem closure_intersects [CompactSpace X]
    (num : RankOne F n) (geom : SuppliesMetrics F vol (n^2)) (x : X) (hx : F.regular x) :
    (closure (F.leaf x) ∩ F.singular).Nonempty :=
  F.no_exceptional_iff.mp (no_exceptional num geom) x hx

/-- Specialize the numerical part to the formula c₁(N)=(d+2)H.
Identifying the Atlas with a projective foliation and proving the
Bott and analytic hypotheses are outside this specialization. -/
theorem degree_closure [CompactSpace X] (d : ℕ)
    (bott : F.singular = ∅ → ((d : ℝ) + 2)^2 = 0)
    (pair : ∀ x, F.CompactLeaf x → ∃ a : ℝ, 0 < a ∧ ((d : ℝ)+2)*a = 0)
    (geom : SuppliesMetrics F vol (((d : ℝ)+2)^2)) (x : X) (hx : F.regular x) :
    (closure (F.leaf x) ∩ F.singular).Nonempty :=
  closure_intersects ⟨by positivity, bott, pair⟩ geom x hx

theorem no_regular_compact [CompactSpace X] (num : RankOne F n)
    (geom : SuppliesMetrics F vol (n^2)) {K : Set X} (hK : F.RegularCompact K) : False := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have sub : closure (F.leaf x) ⊆ K :=
    closure_minimal (fun _ hy => hK.saturated hx hy) hK.compact.isClosed
  obtain ⟨p, hp, hn⟩ := closure_intersects num geom x (hK.regular hx)
  exact hn (hK.regular (sub hp))

end LeafClosure

section Gauss
variable {X I T B D : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- If a connected fiber is tangent, local uniqueness of plaques propagates
membership in M along the whole fiber. The local uniqueness is an input. -/
theorem propagate {F : Atlas X I T} {M E : Set X}
    (closed : IsClosed M) (sat : F.Saturated M) (conn : IsPreconnected E)
    (meets : (E ∩ M).Nonempty)
    (tangent : ∀ x ∈ E ∩ M, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ E ⊆ F.leaf x) :
    E ⊆ M := by
  let U := (closure (E \ M))ᶜ
  have local_in : E ∩ M ⊆ U := by
    rintro x ⟨hx,hm⟩ hcl
    obtain ⟨V, ho, hv, hs⟩ := tangent x ⟨hx,hm⟩
    obtain ⟨z, hz, he, hn⟩ := mem_closure_iff.mp hcl V ho hv
    exact hn (sat hm (hs ⟨hz,he⟩))
  have sub : E ∩ U ⊆ M := by
    rintro x ⟨he, hu⟩
    by_contra hn
    exact hu (subset_closure (show x ∈ E \ M from ⟨he,hn⟩))
  have hcover : E ⊆ U ∪ Mᶜ := by
    intro x hx
    by_cases hm : x ∈ M
    · exact Or.inl (local_in ⟨hx, hm⟩)
    · exact Or.inr hm
  have hd : E ∩ (U ∩ Mᶜ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro x ⟨he, hu, hm⟩
    exact hm (sub ⟨he,hu⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp conn U Mᶜ
      isClosed_closure.isOpen_compl closed.isOpen_compl hcover hd with h|h
  · exact fun x hx => sub ⟨hx, h hx⟩
  · obtain ⟨x,hx,hm⟩ := meets
    exact False.elim (h hx hm)

end Gauss
end Levi.Applications
