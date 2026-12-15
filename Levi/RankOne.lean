import Levi.Conclusions

/-!
# Obtaining the numerical hypotheses for the minimal set argument

A line with its actual symmetric pairing, a Kähler generator and the
normal class are the cohomological data. Duality, de Rham/Chern–Weil
identifications, the analytic metric, and the existence of the flat
representatives at class zero must still be supplied.
-/

noncomputable section
namespace Levi.RankOne
open MeasureTheory Set
open Levi.Applications Levi.FlowBox Levi.Integration Levi.Chern

variable {V X I : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace X]

structure Line (V : Type*) [AddCommGroup V] [Module ℝ V] where
  H : V
  Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  span : ∀ v, ∃ t : ℝ, v = t • H
  unit : Q H H = 1

namespace Line
variable (L : Line V)

def degree (v : V) := L.Q v L.H

theorem repr (v : V) : v = L.degree v • L.H := by
  obtain ⟨t, rfl⟩ := L.span v
  simp [degree, L.unit]

theorem pair (u v : V) : L.Q u v = L.degree u * L.degree v := by
  conv_lhs => rw [L.repr u, L.repr v]
  simp [L.unit, mul_comm]

theorem isotropic {v : V} (hz : L.Q v v = 0) : v = 0 := by
  rw [L.pair] at hz
  rw [L.repr v, isotropic_zero hz, zero_smul]

theorem orthogonal {u v : V} (hu : u ≠ 0) (h : L.Q u v = 0) : v = 0 := by
  rw [L.pair] at h
  rcases mul_eq_zero.mp h with h|h
  · exact False.elim (hu (by rw [L.repr u, h, zero_smul]))
  · rw [L.repr v, h, zero_smul]

theorem transfer {v : V} (h : L.Q v ((2 : ℝ) • v) = 0) : v = 0 := by
  rw [map_smul, smul_eq_mul] at h
  exact L.isotropic (by linarith)

/-- Restriction to the image of the second homology of the hypersurface.
The pairing with a displaced normal double cover is the geometric input. -/
theorem no_positive_cycle {v k : V} (h : L.Q v ((2 : ℝ) • v) = 0)
    (hp : 0 < L.Q v k) : False := by
  rw [L.transfer h, map_zero, LinearMap.zero_apply] at hp
  exact lt_irrefl _ hp

end Line

omit [TopologicalSpace X] in
/-- Regular connections with local forms b dt yield vanishing square.
The pointwise calculation uses the actual double-complex product rule. -/
theorem bott_square {R : Type*} [Ring R] [Algebra ℂ R]
    [MeasurableSpace X] (vol : Measure X) (s : ℝ)
    (D : X → Transgression.Calculus R) (b t : X → R)
    (ev : X → R →ₗ[ℂ] ℂ)
    (hb : ∀ x, (D x).s (b x) = b x)
    (ht : ∀ x, (D x).s (t x) = -t x)
    (hd : ∀ x, (D x).d (t x) = 0)
    (hc : (∫ x, (ev x ((D x).P (b x * t x) ^ 2)).re ∂vol) = cw s) : s = 0 := by
  have hz (x : X) := (D x).P_vertical_sq (hb x) (ht x) (hd x)
  simp only [hz, map_zero, Complex.zero_re, integral_zero, cw] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left (by positivity)

variable [MeasurableSpace X] {vol : Measure X} {B : Boxes X I}

/-- The function is the density of the nonnegative differential term in
a unitary flat frame. If it vanishes, Ψ is closed. The last field supplies
its positive pairing and the square computed by the de Rham product. -/
structure FlatCase (vol : Measure X) (L : Line V) where
  f : X → ℝ
  continuous : Continuous f
  integrable : Integrable f vol
  nonnegative : 0 ≤ f
  stokes : (∫ x, f x ∂vol) = 0
  closed : (∀ x, f x = 0) → ∃ p k : V, 0 < L.Q p k ∧ L.Q p p = 0

theorem impossible [vol.IsOpenPosMeasure] {L : Line V} (A : FlatCase vol L) : False := by
  apply flat_impossible A.continuous A.integrable A.nonnegative A.stokes
  intro hz
  obtain ⟨p,k,hp,h0⟩ := A.closed hz
  exact ⟨L.degree p, L.degree k, by rwa [← L.pair], by rwa [← L.pair]⟩

structure Geometry (B : Boxes X I) (vol : Measure X) (L : Line V) (N : V) : Prop where
  flat : N = 0 → Nonempty (FlatCase vol L)
  bott : B.atlas.singular = ∅ → L.Q N N = 0
  restriction : ∀ x, B.atlas.CompactLeaf x →
    ∃ C k : V, 0 < L.Q C k ∧ L.Q N C = 0

variable [vol.IsOpenPosMeasure] {L : Line V} {N : V}

theorem Geometry.normal (A : Geometry B vol L N) : N ≠ 0 := by
  intro hz
  exact impossible (A.flat hz).some

theorem Geometry.positive (A : Geometry B vol L N) : 0 < L.Q N N := by
  rw [L.pair, ← sq]
  apply sq_pos_of_ne_zero
  intro hz
  exact A.normal (by rw [L.repr N, hz, zero_smul])

theorem Geometry.no_compact (A : Geometry B vol L N) : B.atlas.NoCompactLeaf := by
  intro x hx
  obtain ⟨C,k,hp,h0⟩ := A.restriction x hx
  rw [L.orthogonal A.normal h0, map_zero, LinearMap.zero_apply] at hp
  exact lt_irrefl _ hp

theorem Geometry.singular (A : Geometry B vol L N) : B.atlas.singular.Nonempty := by
  by_contra h
  exact A.positive.ne' (A.bott (not_nonempty_iff_eq_empty.mp h))

variable [T2Space X] [PreconnectedSpace X]
    {R W : Type*} [Ring R] [Algebra ℂ R] [Ring W] [Algebra ℂ W]

/-- Full conditional implication with a cohomological line instead of
assuming nonzero degree or absence of compact leaves. -/
theorem exclude (A : Geometry B vol L N)
    (metrics : Conclusions.OnWitness B vol (L.Q N N) R W) :
    ∀ K, ¬ B.atlas.Exceptional K := by
  intro K hk
  have hK := B.atlas.exceptional_witness A.singular A.no_compact hk
  obtain ⟨S⟩ := metrics K hK
  exact not_lt.mpr S.nonpos A.positive

theorem closures [CompactSpace X] (A : Geometry B vol L N)
    (metrics : Conclusions.OnWitness B vol (L.Q N N) R W) :
    ∀ x, B.atlas.regular x → (closure (B.atlas.leaf x) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (exclude A metrics)

end Levi.RankOne
