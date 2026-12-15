import Levi.PencilBranches
import Levi.PencilCollarFlux

/-!
# Enumeration of the moving roots on a bounded piece

At an ordinary parameter the polar function has simple zeros and no
boundary zeros. Compactness of the closed piece makes the zero set
finite. For nearby parameters the implicit function theorem supplies
all the roots, with the same indexing, even on a disconnected piece.
The metric and the pointwise boundary bounds then give the input to
Green's identity without an assumed choice of branches.
-/

noncomputable section
namespace Levi.ConePencil.MetricFamily
open Set Filter Topology Metric
open scoped ContDiff

/-- Local information at a fixed parameter in a bounded chart. The
interior hypothesis includes analyticity of the polar function there. -/
structure RawPiece (z : ℂ) where
  family : MetricFamily
  D : Set ℂ
  openD : IsOpen D
  bounded : Bornology.IsBounded D
  boundary : Sliced (frontier D)
  interior : ∀ w ∈ D, family.Interior z w
  smoothU : ∀ w ∈ D, ContDiffAt ℝ ∞ (fun a => family.U (z,a)) w
  smoothZ : ∀ w ∈ D, ContDiffAt ℝ ∞ (baseU family.U z) w
  control : ∀ x ∈ frontier D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝[D] x,
    |Real.log (infDist v Dᶜ) + Real.log (family.ρ z v)| ≤ C ∧
    ‖family.r z v‖ ≤ C * infDist v Dᶜ
  holP : ∀ w ∈ frontier D, AnalyticAt ℂ family.P (z,w)
  noBoundary : ∀ w ∈ frontier D, family.p z w ≠ 0
  simple : ∀ w ∈ D, family.p z w = 0 → deriv (family.p z) w ≠ 0

namespace RawPiece

variable {z : ℂ} (V : RawPiece z)

/-- The zeros in the original chart before choosing the branches. -/
def zeros := {w ∈ V.D | V.family.p z w = 0}

theorem hol_closure (w) (hw : w ∈ closure V.D) : AnalyticAt ℂ V.family.P (z,w) := by
  by_cases h : w ∈ V.D
  · exact (V.interior w h).holP
  exact V.holP w (by rw [V.openD.frontier_eq]; exact ⟨hw,h⟩)

theorem mem_zeros (w) (hw : w ∈ closure V.D) (he : V.family.p z w = 0) : w ∈ V.zeros := by
  refine ⟨?_,he⟩
  by_contra hn
  exact V.noBoundary w (by rw [V.openD.frontier_eq]; exact ⟨hw,hn⟩) he

private theorem germ (w : V.zeros) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s z ∧ s z = w.val ∧
      (∀ᶠ t in 𝓝 z, V.family.P (t,s t) = 0 ∧
        fderiv ℂ V.family.P (t,s t) (0,1) ≠ 0) ∧
      ∀ᶠ p in 𝓝 (z,w.val), V.family.P p = 0 → p.2 = s p.1 := by
  have ha := (V.interior _ w.property.1).holP
  apply root_germ ha w.property.2
  have hd : deriv (V.family.p z) w.val = fderiv ℂ V.family.P (z,w.val) (0,1) :=
    (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt w.val
      ((hasDerivAt_const w.val z).prodMk (hasDerivAt_id' w.val))).deriv
  rw [← hd]
  exact V.simple _ w.property.1 w.property.2

/-- The zero set is finite by a finite cover of the closed piece by
neighborhoods containing at most one zero each. -/
theorem finite : V.zeros.Finite := by
  let U := fun w => {v | V.family.p z v = 0 → v = w}
  have hU (w) (hw : w ∈ closure V.D) : U w ∈ 𝓝 w := by
    have ht : Tendsto (fun t => (z,t)) (𝓝 w) (𝓝 (z,w)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    by_cases he : V.family.p z w = 0
    · obtain ⟨s,_,hs,_,hu⟩ := V.germ ⟨w,V.mem_zeros _ hw he⟩
      filter_upwards [ht.eventually hu] with t hv
      exact fun h => (hv h).trans hs
    have hn := (V.hol_closure w hw).continuousAt.eventually_ne
      (show V.family.P (z,w) ≠ 0 from he)
    filter_upwards [ht.eventually hn] with t hv
    exact fun h => (hv h).elim
  obtain ⟨T,_,hT⟩ := V.bounded.isCompact_closure.elim_nhds_subcover U hU
  apply T.finite_toSet.subset
  intro v hv
  obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp (hT (subset_closure hv.1))
  exact (h hv.2).symm ▸ hw

def n := Nat.card V.zeros

theorem n_eq : V.n = V.zeros.ncard := Set.Nat.card_coe_set_eq _

def index : Fin V.n ≃ V.zeros :=
  letI := V.finite.to_subtype
  (Finite.equivFin V.zeros).symm

/-- The branch through the j-th zero. -/
def s (j : Fin V.n) := (V.germ (V.index j)).choose

theorem hol (j : Fin V.n) : AnalyticAt ℂ (V.s j) z :=
  (V.germ (V.index j)).choose_spec.1

theorem at_base (j : Fin V.n) : V.s j z = (V.index j).val :=
  (V.germ (V.index j)).choose_spec.2.1

theorem inside (j : Fin V.n) : V.s j z ∈ V.D :=
  (V.at_base j).symm ▸ (V.index j).property.1

theorem roots (j : Fin V.n) : ∀ᶠ t in 𝓝 z, V.family.p t (V.s j t) = 0 :=
  (V.germ (V.index j)).choose_spec.2.2.1.mono fun _ h => h.1

theorem zero (j : Fin V.n) : V.family.p z (V.s j z) = 0 := (V.roots j).self_of_nhds

theorem local_unique (j : Fin V.n) :
    ∀ᶠ p in 𝓝 (z,V.s j z), V.family.P p = 0 → p.2 = V.s j p.1 := by
  rw [V.at_base]
  exact (V.germ (V.index j)).choose_spec.2.2.2

theorem exhaustive (w) (hw : w ∈ V.D) (h : V.family.p z w = 0) : ∃ j, V.s j z = w := by
  let x : V.zeros := ⟨w,hw,h⟩
  refine ⟨V.index.symm x,?_⟩
  rw [V.at_base,V.index.apply_symm_apply]

theorem distinct : Function.Injective (fun j => V.s j z) := by
  intro i j he
  apply V.index.injective
  apply Subtype.ext
  exact (V.at_base i).symm.trans (he.trans (V.at_base j))

/-- A local hypothesis holding for every incident root in a neighborhood
of the fixed point holds along the chosen branch. -/
theorem along (j : Fin V.n) {Q : ℂ × ℂ → Prop}
    (h : ∀ᶠ p in 𝓝 (z,V.s j z), V.family.P p = 0 → Q p) :
    ∀ᶠ t in 𝓝 z, Q (t,V.s j t) := by
  have ht : Tendsto (fun t => (t,V.s j t)) (𝓝 z) (𝓝 (z,V.s j z)) :=
    tendsto_id.prodMk_nhds (V.hol j).continuousAt
  filter_upwards [ht.eventually h,V.roots j] with t hq hr
  exact hq hr

theorem eventually_simple (j : Fin V.n) :
    ∀ᶠ t in 𝓝 z, deriv (V.family.p t) (V.s j t) ≠ 0 := by
  have hh := ((V.interior _ (V.inside j)).holP).eventually_analyticAt
  have ha := V.along j (Q := AnalyticAt ℂ V.family.P) (hh.mono fun _ h _ => h)
  filter_upwards [ha,(V.germ (V.index j)).choose_spec.2.2.1] with t ht hd
  have he : deriv (V.family.p t) (V.s j t) = fderiv ℂ V.family.P (t,V.s j t) (0,1) :=
    (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt (V.s j t)
      ((hasDerivAt_const (V.s j t) t).prodMk (hasDerivAt_id' (V.s j t)))).deriv
  exact he.symm ▸ hd.2

/-- Compactness makes the neighborhoods of uniqueness uniform in the
parameter. No further roots enter the piece from its boundary. -/
theorem eventually_exhaustive :
    ∀ᶠ t in 𝓝 z, ∀ w ∈ closure V.D, V.family.p t w = 0 → ∃ j, V.s j t = w := by
  let H := {q : ℂ × ℂ | V.family.P q = 0 → ∃ j, V.s j q.1 = q.2}
  have hh : ({z} : Set ℂ) ×ˢ closure V.D ⊆ _root_.interior H := by
    rintro ⟨t,w⟩ ⟨(ht : t = z),hw⟩
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : V.family.P (z,w) = 0
    · obtain ⟨j,hj⟩ := V.exhaustive _ (V.mem_zeros _ hw he).1 he
      have hu := V.local_unique j
      rw [hj] at hu
      filter_upwards [hu] with q hq
      exact fun h => ⟨j,(hq h).symm⟩
    filter_upwards [(V.hol_closure w hw).continuousAt.eventually_ne he] with q hq
    exact fun h => (hq h).elim
  obtain ⟨U,W,hu,_,hz,hw,ha⟩ := generalized_tube_lemma isCompact_singleton
    V.bounded.isCompact_closure isOpen_interior hh
  filter_upwards [hu.mem_nhds (hz (mem_singleton _))] with t ht
  intro w hw'
  exact (show (t,w) ∈ H from interior_subset (ha ⟨ht,hw hw'⟩))

/-- The nearby divisor has exactly the same labels, all simple and
strictly interior. -/
theorem nearby :
    ∀ᶠ t in 𝓝 z, Function.Injective (fun j => V.s j t) ∧
      (∀ j, V.s j t ∈ V.D ∧ V.family.p t (V.s j t) = 0 ∧
        deriv (V.family.p t) (V.s j t) ≠ 0) ∧
      (∀ w ∈ closure V.D, V.family.p t w = 0 → ∃! j, V.s j t = w) := by
  have hi := eventually_injective_at (a := fun t j => V.s j t)
    (fun j => (V.hol j).continuousAt) V.distinct
  have hb : ∀ᶠ t in 𝓝 z, ∀ j, V.s j t ∈ V.D ∧ V.family.p t (V.s j t) = 0 ∧
      deriv (V.family.p t) (V.s j t) ≠ 0 := by
    apply eventually_all.mpr
    intro j
    exact ((V.hol j).continuousAt.eventually (V.openD.mem_nhds (V.inside j))).and
      ((V.roots j).and (V.eventually_simple j))
  filter_upwards [hi,hb,V.eventually_exhaustive] with t ht h h'
  refine ⟨ht,h,fun w hw he => ?_⟩
  obtain ⟨j,hj⟩ := h' w hw he
  exact ⟨j,hj,fun k hk => ht (hk.trans hj.symm)⟩

/-- Prepare the bounded component for Green's formula. -/
def toBounded : BoundedComponent z :=
  BoundedComponent.of_distance V.family z V.D V.openD V.bounded V.boundary V.interior
    V.smoothU V.smoothZ V.control V.s V.hol V.inside V.roots
    (fun j => V.simple _ (V.inside j) (V.zero j)) V.exhaustive V.distinct

end RawPiece
end Levi.ConePencil.MetricFamily
