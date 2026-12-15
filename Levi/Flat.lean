import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Strictly positive leafwise trace by separation

Part VI, p. 8. The space X is compact. Test functions form a real vector
space P, with the leafwise Laplacian represented by a linear map
D : P → C(X, ℝ). No norm on P and no closed-range assertion are needed.

The separating functional is constructed by the geometric Hahn–Banach
theorem. Its nonempty support is proved by a finite subcover argument,
without appealing to a representation theorem for measures. The basic theorem
takes saturation of this support as input. A second version proves
saturation from a local family of radial test functions with the
chain rule for their leafwise Laplacians, plus finite plaque chains.
-/

open Set

noncomputable section

namespace Levi.Flat

variable {X P : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup P] [Module ℝ P]

/-- Traces which become strictly positive after a change of metric. -/
def improvable (D : P →ₗ[ℝ] C(X, ℝ)) : Set C(X, ℝ) :=
  {f | ∃ h, ∀ x, 0 < f x - D h x}

theorem improvable_open (D : P →ₗ[ℝ] C(X, ℝ)) : IsOpen (improvable D) := by
  have hp : IsOpen {g : C(X, ℝ) | MapsTo g univ (Ioi (0 : ℝ))} :=
    ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_Ioi
  have he : improvable D = ⋃ h : P,
      (fun f : C(X, ℝ) => f - D h) ⁻¹' {g : C(X, ℝ) | MapsTo g univ (Ioi (0 : ℝ))} := by
    ext f
    simp [improvable, MapsTo]
  rw [he]
  exact isOpen_iUnion (fun h => hp.preimage (continuous_id.sub continuous_const))

omit [CompactSpace X] in
theorem improvable_convex (D : P →ₗ[ℝ] C(X, ℝ)) : Convex ℝ (improvable D) := by
  intro f hf g hg a b ha hb hab
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨a • u + b • v, fun x => ?_⟩
  simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hp : 0 < a * (f x - D u x) + b * (g x - D v x) := by
    rcases ha.eq_or_lt with e | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hu x).le)
        (mul_pos (by linarith) (hv x))
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hu x)) (mul_nonneg hb (hv x).le)
  linarith

/-- An unnormalized positive harmonic functional. The second field
includes nontriviality, witnessed by the constant function 1. -/
structure Harmonic (D : P →ₗ[ℝ] C(X, ℝ)) (L : C(X, ℝ) →L[ℝ] ℝ) : Prop where
  positive : ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f
  strict : ∀ f : C(X, ℝ), (∀ x, 0 < f x) → 0 < L f
  annihilates : ∀ h, L (D h) = 0

/-- The dual obstruction. The nonnegativity of b gives equality L(b)=0,
rather than only a bound L(b) ≤ 0. -/
theorem separate {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)}
    (hb : ∀ x, 0 ≤ b x) (hbad : b ∉ improvable D) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ, Harmonic D L ∧ L b = 0 := by
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open
    (improvable_convex D) (improvable_open D) hbad
  have hin (g : C(X, ℝ)) (hg : ∀ x, 0 < g x) : g ∈ improvable D := by
    refine ⟨0, fun x => ?_⟩
    simpa using hg x
  have hstrict : ∀ g : C(X, ℝ), (∀ x, 0 < g x) → 0 < L g := by
    intro g hg
    have h := hL (b + g) (hin _ (fun x => add_pos_of_nonneg_of_pos (hb x) (hg x)))
    rw [map_add] at h
    linarith
  have h1 : 0 < L 1 := hstrict 1 (fun _ => by simp)
  have hpos : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ L g := by
    intro g hg
    by_contra! hneg
    let a := -(L 1) / L g
    have ha : 0 < a := div_pos_of_neg_of_neg (neg_lt_zero.mpr h1) hneg
    have h := hstrict (1 + a • g) (fun x => by
      simp only [ContinuousMap.add_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (hg x)))
    rw [map_add, map_smul, smul_eq_mul, show a * L g = -L 1 from
      div_mul_cancel₀ _ hneg.ne] at h
    linarith
  have hann : ∀ p, L (D p) = 0 := by
    intro p
    apply Classical.byContradiction
    intro hne
    let a := -(L 1) / L (D p)
    have hmem : b + 1 + a • D p ∈ improvable D := by
      refine ⟨a • p, fun x => ?_⟩
      simp only [map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply]
      linarith [hb x]
    have h := hL _ hmem
    rw [map_add, map_add, map_smul, smul_eq_mul,
      show a * L (D p) = -L 1 from div_mul_cancel₀ _ hne] at h
    linarith
  refine ⟨L, ⟨hpos, hstrict, hann⟩, le_antisymm ?_ (hpos b hb)⟩
  apply le_of_not_gt
  intro hbp
  let c := L b / L 1
  have hc := div_pos hbp h1
  have h := hL (c • 1) (hin _ (fun x => by
    simpa only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      using hc))
  rw [map_smul, smul_eq_mul, show c * L 1 = L b from div_mul_cancel₀ _ h1.ne'] at h
  exact lt_irrefl _ h

/-- Duality without any hypothesis on a foliation. -/
theorem improvement_iff {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)}
    (hb : ∀ x, 0 ≤ b x) :
    b ∈ improvable D ↔ ∀ L, Harmonic D L → 0 < L b := by
  constructor
  · rintro ⟨h, hh⟩ L hL
    have hp := hL.strict (b - D h) hh
    rwa [map_sub, hL.annihilates, sub_zero] at hp
  · intro h
    by_contra hbad
    obtain ⟨L, hL, hz⟩ := separate hb hbad
    exact (h L hL).ne' hz

/-- A point of the support is detected by every nonnegative continuous
function that is positive at that point. -/
def support (L : C(X, ℝ) →L[ℝ] ℝ) : Set X :=
  {x | ∀ g : C(X, ℝ), (∀ y, 0 ≤ g y) → 0 < g x → 0 < L g}

theorem support_nonempty {D : P →ₗ[ℝ] C(X, ℝ)} {L : C(X, ℝ) →L[ℝ] ℝ}
    (hL : Harmonic D L) : (support L).Nonempty := by
  classical
  by_contra hbad
  have hex : ∀ x : X, ∃ f : C(X, ℝ), (∀ y, 0 ≤ f y) ∧ 0 < f x ∧ L f ≤ 0 := by
    intro x
    have hnot : x ∉ support L := fun h => hbad ⟨x, h⟩
    simp only [support, mem_setOf_eq] at hnot
    push_neg at hnot
    exact hnot
  choose f hn hp hsmall using hex
  let U : X → Set X := fun x => {y | 0 < f x y}
  have ho (x : X) : IsOpen (U x) := isOpen_lt continuous_const (f x).continuous
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hp x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  have hstrict : 0 < L (∑ x ∈ s, f x) := by
    apply hL.strict
    intro y
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hxs, hxy⟩ := mem_iUnion.mp hx
    rw [ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun z _ => hn z y) ⟨x, hxs, hxy⟩
  rw [map_sum] at hstrict
  exact not_lt_of_ge (Finset.sum_nonpos (fun x _ => hsmall x)) hstrict

omit [CompactSpace X] in
theorem support_closed (L : C(X, ℝ) →L[ℝ] ℝ) : IsClosed (support L) := by
  apply isClosed_of_closure_subset
  intro x hx g hn hp
  have hopen : IsOpen {y | 0 < g y} := isOpen_lt continuous_const g.continuous
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ hopen hp
  exact hy' g hn hy

/-- Leaf transport in a support is the separate analytic input. The
relation need not already be presented as a bundled foliation. -/
def Saturated (leaf : X → X → Prop) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y, leaf x y → y ∈ s

/-- Positivity somewhere on each leaf becomes uniform strict positivity
after changing the metric by the exponential of one test function. -/
theorem positive_trace {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)} (leaf : X → X → Prop)
    (hb : ∀ x, 0 ≤ b x)
    (hleaf : ∀ x, ∃ y, leaf x y ∧ 0 < b y)
    (hsat : ∀ L, Harmonic D L → Saturated leaf (support L)) :
    ∃ h : P, ∀ x, 0 < b x - D h x := by
  apply (improvement_iff (D := D) hb).mpr
  intro L hL
  obtain ⟨x, hx⟩ := support_nonempty hL
  obtain ⟨y, hxy, hy⟩ := hleaf x
  exact hsat L hL x hx y hxy b hb hy

/-- Compactness supplies a uniform positive margin. -/
theorem uniform_trace {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)} (leaf : X → X → Prop)
    (hb : ∀ x, 0 ≤ b x)
    (hleaf : ∀ x, ∃ y, leaf x y ∧ 0 < b y)
    (hsat : ∀ L, Harmonic D L → Saturated leaf (support L)) :
    ∃ h : P, ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ b x - D h x := by
  obtain ⟨h, hh⟩ := positive_trace leaf hb hleaf hsat
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨h, 1, zero_lt_one, fun x => isEmptyElim x⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (b - D h).continuous.continuousOn
  exact ⟨h, b x - D h x, hh x, fun y => hx (mem_univ y)⟩

/-- Another sufficient analytic hypothesis. For instance a positive
leafwise diffusion may produce g from f, provided it spreads positivity
and g - f is a uniform limit of Laplacians of test functions. -/
def Transfer (leaf : X → X → Prop) (D : P →ₗ[ℝ] C(X, ℝ)) : Prop :=
  ∀ x y, leaf x y → ∀ f : C(X, ℝ), (∀ z, 0 ≤ f z) → 0 < f y →
    ∃ g : C(X, ℝ), (∀ z, 0 ≤ g z) ∧ 0 < g x ∧ g - f ∈ closure (range D)

omit [CompactSpace X] in
theorem saturated_of_transfer {D : P →ₗ[ℝ] C(X, ℝ)} {leaf : X → X → Prop}
    (htransfer : Transfer leaf D) (L : C(X, ℝ) →L[ℝ] ℝ) (hL : Harmonic D L) :
    Saturated leaf (support L) := by
  have hker : closure (range D) ⊆ {f | L f = 0} := by
    refine closure_minimal ?_ (isClosed_eq L.continuous continuous_const)
    rintro _ ⟨h, rfl⟩
    exact hL.annihilates h
  intro x hx y hxy f hf hy
  obtain ⟨g, hg, hp, hdiff⟩ := htransfer x y hxy f hf hy
  have he : L (g - f) = 0 := hker hdiff
  rw [map_sub] at he
  exact (hx g hg hp).trans_eq (sub_eq_zero.mp he)

theorem uniform_trace_of_transfer {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)}
    {leaf : X → X → Prop} (hb : ∀ x, 0 ≤ b x)
    (hleaf : ∀ x, ∃ y, leaf x y ∧ 0 < b y)
    (htransfer : Transfer leaf D) :
    ∃ h : P, ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ b x - D h x :=
  uniform_trace leaf hb hleaf (saturated_of_transfer htransfer)

section Plaque

open scoped Topology
open Filter

/-- The analytic profile inside a smooth radial cutoff. It is used
only at a > 0. The cutoff itself is extended by zero for a ≤ 0. -/
def profile (k a : ℝ) : ℝ := Real.exp (-k / a)

theorem profile_deriv (k : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (profile k) (Real.exp (-k / a) * (k / a ^ 2)) a := by
  have h := ((hasDerivAt_const a (-k)).div (hasDerivAt_id' a) ha).exp
  simpa [profile] using h

theorem profile_second (k : ℝ) {a : ℝ} (ha : a ≠ 0) :
    deriv (deriv (profile k)) a = Real.exp (-k / a) * k * (k - 2 * a) / a ^ 4 := by
  have he : deriv (profile k) =ᶠ[𝓝 a] fun s => profile k s * (k / s ^ 2) :=
    (eventually_ne_nhds ha).mono (fun _ hs => (profile_deriv k hs).deriv)
  have hdiv := (hasDerivAt_const a k).div ((hasDerivAt_id' a).pow 2) (pow_ne_zero 2 ha)
  rw [he.deriv_eq]
  convert ((profile_deriv k ha).mul hdiv).deriv using 1
  simp only [profile, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Quantitative positivity on an annulus. Here a = 1 - q where q
is a normalized squared plaque coordinate radius. G stands for |∇a|²,
d for Δa. -/
theorem annular_positive {m M a G d : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (ha : 0 < a) (ht : a ≤ 1)
    (hg : m ≤ G) (hd : -M ≤ d) :
    let k := 3 + M / m
    0 < deriv (deriv (profile k)) a * G + deriv (profile k) a * d := by
  let k := 3 + M / m
  have hk : 0 < k := by unfold k; positivity
  have h1 : 0 < k - 2 * a := by
    unfold k
    linarith [div_nonneg hM hm.le]
  have h2 : M < (k - 2 * a) * m := by
    unfold k
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hm.ne']
    nlinarith
  have h3 : -M ≤ a ^ 2 * d := by
    have hsq : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg a), mul_le_mul_of_nonneg_right hsq hM]
  have hp : 0 < (k - 2 * a) * G + a ^ 2 * d := by
    linarith [mul_le_mul_of_nonneg_left hg h1.le]
  change 0 < deriv (deriv (profile k)) a * G + deriv (profile k) a * d
  rw [profile_second k ha.ne', (profile_deriv k ha.ne').deriv]
  convert mul_pos (show 0 < Real.exp (-k / a) * k / a ^ 4 by positivity) hp using 1
  field_simp
  ring

/-- Flow-box input for a step from x towards y, where U is an arbitrary
open neighborhood of y missing x. The transverse bump χ is constant on
plaques where the test is active. Outside U but inside the active region,
a = 1 - q is away from its critical center, giving a lower bound on G.
Only the existence and Laplacian formula for the smooth tests are used.
The coordinates, squared gradient, Laplacian and χ are fixed for all k. -/
structure PlaqueData (D : P →ₗ[ℝ] C(X, ℝ)) (x : X) (U : Set X) where
  a : X → ℝ
  G : X → ℝ
  d : X → ℝ
  χ : X → ℝ
  m : ℝ
  M : ℝ
  hm : 0 < m
  hM : 0 ≤ M
  hχ : ∀ z, 0 ≤ χ z
  active : 0 < a x ∧ 0 < χ x
  bounds : ∀ z ∉ U, 0 < a z → 0 < χ z → a z ≤ 1 ∧ m ≤ G z ∧ -M ≤ d z
  chain : ∀ k : ℝ, 0 < k → ∃ p : P, ∀ z, D p z = if 0 < a z then
    χ z * (deriv (deriv (profile k)) (a z) * G z + deriv (profile k) (a z) * d z)
    else 0

omit [CompactSpace X] in
theorem plaque_test {D : P →ₗ[ℝ] C(X, ℝ)} {x : X} {U : Set X} (hx : x ∉ U)
    (s : PlaqueData D x U) : ∃ p, 0 < D p x ∧ ∀ z ∉ U, 0 ≤ D p z := by
  let k := 3 + s.M / s.m
  have hk : 0 < k := by
    have hm := s.hm
    have hM := s.hM
    unfold k
    positivity
  obtain ⟨p, hp⟩ := s.chain k hk
  have hpos : ∀ z ∉ U, 0 < s.a z → 0 < s.χ z → 0 < D p z := by
    intro z hz ha hc
    obtain ⟨ha', hg, hd⟩ := s.bounds z hz ha hc
    rw [hp z, if_pos ha]
    exact mul_pos hc (annular_positive s.hm s.hM ha ha' hg hd)
  refine ⟨p, hpos x hx s.active.1 s.active.2, ?_⟩
  intro z hz
  by_cases ha : 0 < s.a z
  · rcases (s.hχ z).eq_or_lt with hc | hc
    · rw [hp z, if_pos ha, ← hc, zero_mul]
    · exact (hpos z hz ha hc).le
  · rw [hp z, if_neg ha]

/-- A function with a positive Laplacian at x, and nonnegative
Laplacian away from U, detects every harmonic support meeting x.
A large multiple of the original test function absorbs the negative
part on U. -/
theorem transport_step {D : P →ₗ[ℝ] C(X, ℝ)} {L : C(X, ℝ) →L[ℝ] ℝ}
    (hL : Harmonic D L) {x y : X} (hx : x ∈ support L)
    (hbox : ∀ U : Set X, IsOpen U → y ∈ U → x ∉ U → Nonempty (PlaqueData D x U)) :
    y ∈ support L := by
  intro f hn hy
  by_cases hf : 0 < f x
  · exact hx f hn hf
  let U := {z | f y / 2 < f z}
  have hnot : x ∉ U := fun h => hf (lt_trans (half_pos hy) h)
  obtain ⟨s⟩ := hbox U (isOpen_lt continuous_const f.continuous) (half_lt_self hy) hnot
  obtain ⟨p, hp, hsign⟩ := plaque_test hnot s
  let c := (‖D p‖ + 1) / (f y / 2)
  have hc : 0 < c := by unfold c; positivity
  have hnonneg : ∀ z, 0 ≤ (c • f + D p) z := by
    intro z
    rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    by_cases hz : z ∈ U
    · have hmul := mul_le_mul_of_nonneg_left (show f y / 2 ≤ f z from le_of_lt hz) hc.le
      rw [show c * (f y / 2) = ‖D p‖ + 1 from div_mul_cancel₀ _ (half_pos hy).ne'] at hmul
      have hnorm : |D p z| ≤ ‖D p‖ := by
        rw [← Real.norm_eq_abs]
        exact (D p).norm_coe_le_norm z
      linarith [(abs_le.mp hnorm).1]
    · exact add_nonneg (mul_nonneg hc.le (hn z)) (hsign z hz)
  have hpos : 0 < L (c • f + D p) := hx _ hnonneg (by
    rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hn x)) hp)
  rw [map_add, map_smul, smul_eq_mul, hL.annihilates, add_zero] at hpos
  exact pos_of_mul_pos_right hpos hc.le

/-- Local plaque steps propagate along any finite chain. -/
theorem saturated_of_plaques {D : P →ₗ[ℝ] C(X, ℝ)} {link leaf : X → X → Prop}
    (hchain : ∀ x y, leaf x y → Relation.ReflTransGen link x y)
    (hboxes : ∀ x y, link x y → ∀ U : Set X, IsOpen U → y ∈ U → x ∉ U →
      Nonempty (PlaqueData D x U))
    (L : C(X, ℝ) →L[ℝ] ℝ) (hL : Harmonic D L) :
    Saturated leaf (support L) := by
  intro x hx y hxy
  have hpath : ∀ z, Relation.ReflTransGen link x z → z ∈ support L := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ he ih => exact transport_step hL ih (hboxes _ _ he)
  exact hpath y (hchain x y hxy)

/-- The local-test version of the main result, with neither support
saturation nor a harmonic-measure disintegration theorem as a premise. -/
theorem uniform_trace_of_plaques {D : P →ₗ[ℝ] C(X, ℝ)} {b : C(X, ℝ)}
    {link leaf : X → X → Prop} (hb : ∀ x, 0 ≤ b x)
    (hleaf : ∀ x, ∃ y, leaf x y ∧ 0 < b y)
    (hchain : ∀ x y, leaf x y → Relation.ReflTransGen link x y)
    (hboxes : ∀ x y, link x y → ∀ U : Set X, IsOpen U → y ∈ U → x ∉ U →
      Nonempty (PlaqueData D x U)) :
    ∃ h : P, ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ b x - D h x :=
  uniform_trace leaf hb hleaf (saturated_of_plaques hchain hboxes)

end Plaque

end Levi.Flat

end
