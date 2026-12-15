import Levi.Scroll
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Two separate tests on a torus (Part VI)
The obstruction uses only holomorphic separation on entire curves.
The exhaustion is proved proper directly on the open regular part where
the base primitive can be multivalued. Only |sin(phase)| must descend.
No equivalence between strict plurisubharmonic exhaustions and Stein
manifolds is postulated in this module.
-/
noncomputable section
open Set
namespace Levi.Stein

variable {X : Type*} [TopologicalSpace X]

/-- Relative compactness and holomorphic separation force an entire
curve to be constant. Functions are represented by arbitrary extensions
off U. Only their continuity on U and their pullbacks are used. -/
theorem constant_of_separation {U K : Set X} {f : ℂ → X}
    (hk : IsCompact K) (sub : K ⊆ U) (hf : ∀ z, f z ∈ K)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ a : X → ℂ,
      ContinuousOn a U ∧ Differentiable ℂ (a ∘ f) ∧ a x ≠ a y) :
    ∀ z w, f z = f w := by
  intro z w
  by_contra h
  obtain ⟨a,ha,hd,he⟩ := sep (f z) (sub (hf z)) (f w) (sub (hf w)) h
  have hs : range (a ∘ f) ⊆ a '' K := by
    rintro _ ⟨u,rfl⟩
    exact ⟨f u,hf u,rfl⟩
  exact he (hd.apply_eq_apply_of_bounded
    ((hk.image_of_continuousOn (ha.mono sub)).isBounded.subset hs) z w)

/-- If M is invariant under a complex translation direction the
complement fails the preceding separation condition. We allow the
direction to have nonclosed image. -/
theorem invariant_obstruction [AddCommGroup X] [IsTopologicalAddGroup X]
    [CompactSpace X] {M : Set X} (closed : IsClosed M) (v : ℂ →+ X)
    (nonzero : ∃ t, v t ≠ 0) (inv : ∀ x ∈ M, ∀ z, x + v z ∈ M)
    {p : X} (hp : p ∉ M) :
    ¬ ∀ x ∈ Mᶜ, ∀ y ∈ Mᶜ, x ≠ y → ∃ a : X → ℂ,
      ContinuousOn a Mᶜ ∧ Differentiable ℂ (fun z => a (p + v z)) ∧ a x ≠ a y := by
  intro sep
  let f : ℂ → X := fun z => p + v z
  have hsub : closure (range f) ⊆ Mᶜ := by
    intro q hq hm
    have hshift : IsClosed {x : X | q + p - x ∈ M} :=
      closed.preimage (continuous_const.sub continuous_id)
    have hs : range f ⊆ {x : X | q + p - x ∈ M} := by
      rintro _ ⟨z, rfl⟩
      change q + p - (p + v z) ∈ M
      rw [show q + p - (p + v z) = q + v (-z) by rw [map_neg]; abel]
      exact inv q hm _
    have hb : q + p - q ∈ M := closure_minimal hs hshift hq
    exact hp (by simpa using hb)
  obtain ⟨z,hz⟩ := nonzero
  have he : p + v z = p + v 0 := constant_of_separation (f := f)
    isClosed_closure.isCompact hsub (fun t => subset_closure (mem_range_self t)) sep z 0
  exact hz ((add_left_cancel he).trans (map_zero v))

/-- Restrict to a compact sublevel of the pullback of the base exhaustion
and replace the logarithmic inequality by a closed inequality there.
This works even when the phase has no global real lift. -/
theorem compact_sublevels {U : Set X} {ψ level : X → ℝ}
    (hbase : ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ψ x ≤ c})
    (hp : ContinuousOn ψ U) (hl : ContinuousOn level U)
    (hone : ∀ x ∈ U, level x ≤ 1) (c : ℝ) :
    IsCompact {x | x ∈ U ∧ 0 < level x ∧ ψ x - Real.log (level x) ≤ c} := by
  let K := {x | x ∈ U ∧ ψ x ≤ c}
  have hk : IsCompact K := hbase c
  have ks : K ⊆ U := fun _ h => h.1
  letI := isCompact_iff_compactSpace.mp hk
  have ha : Continuous (fun x : K => ψ x) := continuousOn_iff_continuous_restrict.mp (hp.mono ks)
  have hb : Continuous (fun x : K => level x) := continuousOn_iff_continuous_restrict.mp (hl.mono ks)
  have hc : IsClosed {x : K | Real.exp (ψ x - c) ≤ level x} :=
    isClosed_le (Real.continuous_exp.comp (ha.sub (continuous_const (y := c)))) hb
  have he : {x | x ∈ U ∧ 0 < level x ∧ ψ x - Real.log (level x) ≤ c} =
      (Subtype.val : K → X) '' {x : K | Real.exp (ψ x - c) ≤ level x} := by
    ext x
    constructor
    · rintro ⟨hx,hpos,hc'⟩
      have hpc : ψ x ≤ c := by linarith [Real.log_nonpos hpos.le (hone x hx)]
      refine ⟨⟨x,hx,hpc⟩, ?_, rfl⟩
      change Real.exp (ψ x - c) ≤ level x
      rw [← Real.le_log_iff_exp_le hpos]
      linarith
    · rintro ⟨y,hy,rfl⟩
      change Real.exp (ψ y - c) ≤ level y at hy
      have hpos := lt_of_lt_of_le (Real.exp_pos _) hy
      refine ⟨y.property.1,hpos,?_⟩
      rw [← Real.le_log_iff_exp_le hpos] at hy
      linarith
  rw [he]
  exact hc.isCompact.image continuous_subtype_val

/-- The levels of the scroll barrier of p. 3 are a special case. -/
theorem scroll_exhaustion {U : Set X} {ψ y : X → ℝ}
    (hbase : ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ψ x ≤ c})
    (hp : ContinuousOn ψ U) (hl : ContinuousOn (fun x => |Real.sin (y x)|) U)
    (c : ℝ) :
    IsCompact {x | x ∈ U ∧ Real.sin (y x) ≠ 0 ∧ ψ x + Scroll.barrier (y x) ≤ c} := by
  simpa only [abs_pos, Scroll.barrier, sub_eq_add_neg] using
    compact_sublevels hbase hp hl (fun x _ => Real.abs_sin_le_one _) c

end Levi.Stein
