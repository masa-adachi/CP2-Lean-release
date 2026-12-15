import Levi.Dirichlet
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Proposition 4.2. The smooth lower and upper barriers

Functions defined off K are represented by functions on the ambient space, with
no regularity or value imposed on K. We use smooth cutoffs from the manifold
partition of unity theorem. Nonintegrability on the complement gives arbitrarily
large finite truncated integrals. The Poisson source has mean zero over the
whole space, even if K has positive measure. Solvability of the linear Poisson
equation remains an explicit input to the barrier theorems.
-/

noncomputable section
namespace Levi.Dirichlet
open Filter Function MeasureTheory Set
open scoped Topology Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A smooth function multiplying a cut-off coefficient extends across
the deleted set because the multiplier vanishes on a neighborhood. -/
theorem smooth_truncation {K : Set X} {χ R : X → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hz : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ R x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => χ x * R x) := by
  intro x
  by_cases hx : x ∈ K
  · refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsSet_iff_forall.mp hz x hx] with y hy
    exact by rw [hy,zero_mul]
  · exact (hχ x).smul (hs x hx)

variable [FiniteDimensional ℝ V] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

/-- Any prescribed amount of positive mass can be captured by one smooth
cutoff with compact support in the open complement. -/
theorem smooth_cutoff_mass {R : X → ℝ} (hK : IsClosed K)
    (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ R x) (hr : ∀ x ∈ Kᶜ, 0 ≤ R x)
    (hinf : ¬ IntegrableOn R Kᶜ μ) (B : ℝ) :
    ∃ χ : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 0) ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ Kᶜ ∧
      B < ∫ x, χ x * R x ∂μ := by
  letI : LocallyCompactSpace ↥(Kᶜ : Set X) := hK.isOpen_compl.locallyCompactSpace
  let T (n : ℕ) := Subtype.val '' compactCovering ↥(Kᶜ : Set X) n
  have hc (n : ℕ) : IsCompact (T n) :=
    (isCompact_compactCovering _ n).image continuous_subtype_val
  have hd (n : ℕ) : Disjoint K (T n) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨z,_,rfl⟩
    exact z.property hx
  choose χ hz ho hb using fun n =>
    exists_smooth_zero_one_nhds_of_isClosed I hK (hc n).isClosed (hd n)
  let F (n : ℕ) (x : X) := χ n x * R x
  have hi (n : ℕ) : Integrable (F n) μ :=
    (smooth_truncation (χ n).contMDiff (hz n) hs).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn (n : ℕ) (x : X) : 0 ≤ F n x := by
    by_cases hx : x ∈ K
    · simp [F,(hz n).self_of_nhdsSet x hx]
    · exact mul_nonneg (hb n x).1 (hr x hx)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (Kᶜ.indicator R x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ K
    · exact Eventually.of_forall fun n => by simp [F,(hz n).self_of_nhdsSet x hx,hx]
    let y : ↥(Kᶜ : Set X) := ⟨x,hx⟩
    obtain ⟨N,hN⟩ := exists_mem_compactCovering y
    filter_upwards [eventually_ge_atTop N] with n h
    have he : x ∈ T n := ⟨y,compactCovering_subset _ h hN,rfl⟩
    simp only [indicator_of_mem (show x ∈ Kᶜ from hx),F,(ho n).self_of_nhdsSet x he,one_mul]
  have hex : ∃ n, B < ∫ x, F n x ∂μ := by
    by_contra hnex
    have hbd (n : ℕ) : (∫ x, F n x ∂μ) ≤ B := le_of_not_gt fun h => hnex ⟨n,h⟩
    exact hinf ((integrable_indicator_iff hK.measurableSet.compl).mp
      (Levi.Transverse.finite_energy_of_limit hi hn hbd ht))
  obtain ⟨n,hm⟩ := hex
  refine ⟨χ n,(χ n).contMDiff,hz n,hb n,isClosed_closure.isCompact,?_,hm⟩
  intro x hx h
  exact (not_mem_tsupport_iff_eventuallyEq.mpr (eventually_nhdsSet_iff_forall.mp (hz n) x h)) hx

/-- Explicit normalization on X. In particular no hypothesis about μ K
is required. The function Q only needs to be smooth off K. -/
theorem smooth_forcing {Q : X → ℝ} {A : ℝ}
    (hK : IsClosed K) (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hr : ∀ x ∈ Kᶜ, 0 ≤ Q x - 1 + A)
    (hinf : ¬ IntegrableOn Q Kᶜ μ) (hvol : 0 < μ.real univ) (hA : 0 < A) :
    ∃ h : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ᶠ x in 𝓝ˢ K, h x = -A) ∧
      Integrable h μ ∧ (∫ x, h x ∂μ) = 0 ∧ ∀ x ∈ Kᶜ, 1 ≤ Q x - h x := by
  let R := fun x => Q x - 1 + A
  have hR (x : X) (hx : x ∈ Kᶜ) : ContMDiffAt I 𝓘(ℝ) ∞ R x :=
    ((hs x hx).sub (contMDiffAt_const (c := (1:ℝ)))).add (contMDiffAt_const (c := A))
  have hni : ¬ IntegrableOn R Kᶜ μ := by
    intro hi
    have he : Q = fun x => R x - (A-1) := by funext x; unfold R; ring
    apply hinf
    rw [he]
    exact hi.sub (integrable_const (A-1))
  let B := A * μ.real univ
  obtain ⟨χ,hχ,hz,hb,_,_,hm⟩ := smooth_cutoff_mass hK hR hr hni B
  let J := ∫ x, χ x * R x ∂μ
  let c := B / J
  have hp : 0 < B := mul_pos hA hvol
  have hj : 0 < J := hp.trans hm
  have hcu : c < 1 := (div_lt_one hj).mpr hm
  have hc := smooth_truncation hχ hz hR
  have hi : Integrable (fun x => χ x * R x) μ :=
    hc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨forcing A c χ R,?_,?_,(integrable_const _).add (hi.const_mul c),?_,?_⟩
  · intro x
    exact (contMDiffAt_const (c := -A)).add ((contMDiffAt_const (c := c)).smul (hc x))
  · filter_upwards [hz] with x hx
    simp [forcing,hx]
  · unfold forcing
    rw [integral_add (integrable_const _) (hi.const_mul c),integral_const,smul_eq_mul,
      integral_const_mul]
    change μ.real univ * -A + B/J * J = 0
    rw [div_mul_cancel₀ _ hj.ne']
    unfold B
    ring
  · intro x hx
    have h1 := mul_le_of_le_one_left (hr x hx) (hb x).2
    have h2 := mul_le_of_le_one_left (mul_nonneg (hb x).1 (hr x hx)) hcu.le
    unfold forcing R
    linarith only [h1,h2]

section Collar
omit [ChartedSpace H X] [FiniteDimensional ℝ V] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ]

/-- Fill in the compact core of an estimate already valid near K. -/
theorem bound_from_collar {f : X → ℝ} {C : ℝ} (hc : ContinuousOn f Kᶜ)
    (hb : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → f x ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Kᶜ, f x ≤ B := by
  obtain ⟨U,ho,hu,he⟩ := mem_nhdsSet_iff_exists.mp hb
  obtain ⟨b,hb'⟩ := ho.isClosed_compl.isCompact.bddAbove_image
    (hc.mono (compl_subset_compl.mpr hu))
  refine ⟨max 1 (max b C),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  apply le_trans _ (le_max_right _ _)
  by_cases hxU : x ∈ U
  · exact (he hxU hx).trans (le_max_right _ _)
  · exact (hb' (mem_image_of_mem _ hxU)).trans (le_max_left _ _)

/-- A positive denominator after correction, and E ≤ 2 Q on the collar,
give the global ratio bound required by the lower shift. -/
theorem lower_ratio {E Q h : X → ℝ} {A : ℝ}
    (hs : ContinuousOn Q Kᶜ) (hc : ContinuousOn E Kᶜ)
    (hnear : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → E x ≤ 2 * Q x) (hA : 0 < A)
    (hh : Continuous h) (hz : ∀ᶠ x in 𝓝ˢ K, h x = -A)
    (hpos : ∀ x ∈ Kᶜ, 1 ≤ Q x - h x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Kᶜ, δ * E x ≤ Q x - h x := by
  have hp (x : X) (hx : x ∈ Kᶜ) := zero_lt_one.trans_le (hpos x hx)
  have hcont : ContinuousOn (fun x => E x / (Q x - h x)) Kᶜ :=
    hc.div (hs.sub hh.continuousOn) fun x hx => (hp x hx).ne'
  have heb : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → E x / (Q x - h x) ≤ 2 := by
    filter_upwards [hnear,hz] with x hx he hx'
    exact (div_le_iff₀ (hp x hx')).mpr (by linarith only [he,hx hx',hA])
  obtain ⟨B,hB,hg⟩ := bound_from_collar hcont heb
  exact ⟨B⁻¹,inv_pos.mpr hB,fun x hx =>
    (inv_mul_le_iff₀ hB).mpr ((div_le_iff₀ (hp x hx)).mp (hg x hx))⟩

end Collar

/-- The Poisson input is a linear problem only. Constant shifts preserve
the prescribed Laplacian. No nonlinear solution is part of this assumption. -/
def PoissonSolver (I : ModelWithCorners ℝ V H) (μ : Measure X) (Δ : (X → ℝ) → X → ℝ) : Prop :=
  ∀ h : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ h → (∫ x, h x ∂μ) = 0 →
    ∃ ψ : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      ∀ (C : ℝ) (x : X), Δ (fun y => ψ y - C) x = -h x

/-- The lower barrier in Proposition 4.2, assuming the smooth linear
Poisson solver on the compact manifold. Only the one-sided collar
estimate E ≤ 2 Q from Lemma 3.3 is needed. -/
theorem lower_barrier {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hnear : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → E x ≤ 2 * Q x)
    (hinf : ¬ IntegrableOn Q Kᶜ μ) (hvol : 0 < μ.real univ)
    (solve : PoissonSolver I μ Δ) :
    ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, u x ≤ 0) ∧
      ∀ x ∈ Kᶜ, 0 ≤ Δ u x + Q x - E x * Real.exp (2 * u x) := by
  have hq : ContinuousOn Q Kᶜ := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have hneg : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → -Q x ≤ 0 := by
    filter_upwards [hnear] with x h hx
    linarith only [he x hx,h hx]
  obtain ⟨B,hB,hb⟩ := bound_from_collar hq.neg hneg
  let A := B+2
  have hA : 0 < A := by unfold A; positivity
  have hr (x : X) (hx : x ∈ Kᶜ) : 0 ≤ Q x - 1 + A := by
    have h : -Q x ≤ B := hb x hx
    unfold A
    linarith
  obtain ⟨h,hh,hz,_,hm,hp⟩ := smooth_forcing hK hs hr hinf hvol hA
  obtain ⟨δ,hδ,hd⟩ := lower_ratio hq hc hnear hA hh.continuous hz hp
  obtain ⟨ψ,hψ,hΔ⟩ := solve h hh hm
  obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image hψ.continuous.continuousOn
  let C := max D (D - Real.log δ / 2)
  have htop (x : X) : ψ x ≤ D := hD (mem_image_of_mem _ (mem_univ x))
  refine ⟨fun x => ψ x - C,fun x => (hψ x).sub (contMDiffAt_const (c := C)),
    fun x => sub_nonpos.mpr ((htop x).trans (le_max_left _ _)),?_⟩
  intro x hx
  rw [hΔ]
  have hG : Real.exp (2 * (ψ x - C)) ≤ δ := by
    apply (Real.le_log_iff_exp_le hδ).mp
    unfold C
    linarith only [htop x,le_max_right D (D - Real.log δ / 2)]
  rw [add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hG (he x hx)).trans
    (by rw [mul_comm]; exact hd x hx))


section Upper
omit [SecondCountableTopology X]
variable [μ.IsOpenPosMeasure] {S : Set X}

/-- Prescribe the upper Poisson forcing near the zero set S and near K.
An auxiliary bump disjoint from both sets restores mean zero on X. -/
theorem smooth_upper_forcing {Q : X → ℝ} (hK : IsClosed K)
    (hS : IsClosed S) (hd : Disjoint K S) (hne : (K ∪ S)ᶜ.Nonempty)
    (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x) :
    ∃ h : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ᶠ x in 𝓝ˢ K, h x = 0) ∧
      (∀ᶠ x in 𝓝ˢ S, h x = Q x + 1) ∧ (∫ x, h x ∂μ) = 0 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨χ,hχ,hχ',_⟩ := exists_smooth_zero_one_nhds_of_isClosed I hK hS hd
  obtain ⟨β,hβ,hβ',hb⟩ := exists_smooth_zero_one_nhds_of_isClosed I
    (hK.union hS) (isClosed_singleton (x := p)) (disjoint_singleton_right.mpr hp)
  have hb0 : β p ≠ 0 := by rw [hβ'.self_of_nhdsSet p rfl]; exact one_ne_zero
  have hi : 0 < ∫ x, β x ∂μ :=
    β.contMDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun x => (hb x).1) hb0
  let R := fun x => χ x * (Q x + 1)
  let c := (∫ x, R x ∂μ) / (∫ x, β x ∂μ)
  have hR : ContMDiff I 𝓘(ℝ) ∞ R := smooth_truncation χ.contMDiff hχ
    (fun x hx => (hs x hx).add (contMDiffAt_const (c := (1:ℝ))))
  have hir := hR.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hib := β.contMDiff.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  rw [nhdsSet_union, eventually_sup] at hβ
  refine ⟨fun x => R x - c * β x,fun x =>
    (hR x).sub ((contMDiffAt_const (c := c)).smul (β.contMDiff x)),?_,?_,?_⟩
  · filter_upwards [hχ,hβ.1] with x hx hx'
    simp [R,hx,hx']
  · filter_upwards [hχ',hβ.2] with x hx hx'
    simp [R,hx,hx']
  · rw [integral_sub hir (hib.const_mul c),integral_const_mul]
    unfold c
    rw [div_mul_cancel₀ _ hi.ne',sub_self]

/-- Upper barrier in Proposition 4.2. It suffices that S is a closed set
away from K containing all zeros of E on the complement. -/
theorem upper_barrier {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hS : IsClosed S) (hd : Disjoint K S) (hne : (K ∪ S)ᶜ.Nonempty)
    (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hp : ∀ x ∈ (K ∪ S)ᶜ, 0 < E x)
    (hnear : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → Q x ≤ 2 * E x)
    (solve : PoissonSolver I μ Δ) :
    ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, 0 ≤ u x) ∧
      ∀ x ∈ Kᶜ, Δ u x + Q x - E x * Real.exp (2 * u x) ≤ 0 := by
  obtain ⟨h,hh,hz,ho,hm⟩ := smooth_upper_forcing (μ := μ) hK hS hd hne hs
  have hq : ContinuousOn Q Kᶜ := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have sub : (K ∪ S)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr subset_union_left
  have hcont : ContinuousOn (fun x => (Q x - h x) / E x) (K ∪ S)ᶜ :=
    ((hq.sub hh.continuous.continuousOn).mono sub).div (hc.mono sub) fun x hx => (hp x hx).ne'
  have heb : ∀ᶠ x in 𝓝ˢ (K ∪ S), x ∈ (K ∪ S)ᶜ → (Q x - h x) / E x ≤ 2 := by
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hz,hnear] with x h1 h2 hx
      exact (div_le_iff₀ (hp x hx)).mpr (by rw [h1,sub_zero]; exact h2 (sub hx))
    · filter_upwards [ho] with x h1 hx
      exact (div_le_iff₀ (hp x hx)).mpr (by linarith only [h1,hp x hx])
  obtain ⟨B,hB,hg⟩ := bound_from_collar hcont heb
  obtain ⟨ψ,hψ,hΔ⟩ := solve h hh hm
  obtain ⟨D,hD⟩ := isCompact_univ.bddBelow_image hψ.continuous.continuousOn
  let C := min D (D - Real.log B / 2)
  have hbot (x : X) : D ≤ ψ x := hD (mem_image_of_mem _ (mem_univ x))
  refine ⟨fun x => ψ x - C,fun x => (hψ x).sub (contMDiffAt_const (c := C)),
    fun x => sub_nonneg.mpr ((min_le_left _ _).trans (hbot x)),?_⟩
  intro x hx
  rw [hΔ,add_comm,← sub_eq_add_neg]
  by_cases hx' : x ∈ S
  · have ht := mul_nonneg (he x hx) (Real.exp_pos (2 * (ψ x - C))).le
    linarith only [ho.self_of_nhdsSet x hx',ht]
  have hxs : x ∈ (K ∪ S)ᶜ := fun h => h.elim hx hx'
  have hG : B ≤ Real.exp (2 * (ψ x - C)) := by
    apply (Real.log_le_iff_le_exp hB).mp
    unfold C
    linarith only [hbot x,min_le_right D (D - Real.log B / 2)]
  exact sub_nonpos.mpr (((div_le_iff₀ (hp x hxs)).mp (hg x hxs)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hG (he x hx)))

end Upper

/-- Combine the two constructions from Proposition 4.2 using the limits
of Lemma 3.3 and nonintegrability of Lemma 4.1. The compact complement of
a small neighborhood of K can serve as S in the upper construction, so
there is no need to assume finiteness of the zero set separately. -/
theorem paired_barriers [μ.IsOpenPosMeasure] {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hg : Tendsto E (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop)
    (hr : Tendsto (fun x => Q x / E x) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1))
    (hinf : ¬ IntegrableOn Q Kᶜ μ) (solve : PoissonSolver I μ Δ) :
    ∃ (u v : X → ℝ) (C : ℝ), ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧
      0 < C ∧ (∀ x, -C ≤ u x ∧ u x ≤ 0 ∧ 0 ≤ v x ∧ v x ≤ C) ∧
      (∀ x ∈ Kᶜ, 0 ≤ Δ u x + Q x - E x * Real.exp (2 * u x)) ∧
      (∀ x ∈ Kᶜ, Δ v x + Q x - E x * Real.exp (2 * v x) ≤ 0) := by
  have hp : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → 0 < E x := by
    exact eventually_inf_principal.mp (hg.eventually (eventually_gt_atTop 0))
  have hl : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → E x ≤ 2 * Q x := by
    apply eventually_inf_principal.mp
    filter_upwards [hg.eventually (eventually_gt_atTop 0),
      hr.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with x h1 h2
    have hh : 1/2 < Q x / E x := h2
    linarith only [(lt_div_iff₀ h1).mp hh]
  have hu : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → Q x ≤ 2 * E x := by
    apply eventually_inf_principal.mp
    filter_upwards [hg.eventually (eventually_gt_atTop 0),
      hr.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x h1 h2
    exact ((div_lt_iff₀ h1).mp h2).le
  obtain ⟨U,ho,hsub,heU⟩ := mem_nhdsSet_iff_exists.mp hp
  have hdisj : Disjoint K Uᶜ := disjoint_left.mpr fun _ hk hu' => hu' (hsub hk)
  have hne : (K ∪ Uᶜ)ᶜ.Nonempty := by
    by_contra hh
    have hEq : Kᶜ = Uᶜ := Subset.antisymm
      (fun x hx => by
        by_contra h
        exact hh ⟨x,fun hh' => hh'.elim hx h⟩) (compl_subset_compl.mpr hsub)
    have hq : ContinuousOn Q Kᶜ := fun x hx => (hs x hx).continuousAt.continuousWithinAt
    exact hinf (hq.integrableOn_compact (by rw [hEq]; exact ho.isClosed_compl.isCompact))
  have huv : 0 < μ.real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos μ ⟨hne.choose,mem_univ _⟩).ne' (measure_ne_top _ _)
  have he' (x : X) (hx : x ∈ (K ∪ Uᶜ)ᶜ) : 0 < E x :=
    heU (not_not.mp fun h => hx (Or.inr h)) (fun h => hx (Or.inl h))
  obtain ⟨u,hU,hun,hlu⟩ := lower_barrier hK hs hc he hl hinf huv solve
  obtain ⟨v,hV,hvn,huv'⟩ := upper_barrier hK ho.isClosed_compl hdisj hne hs hc he he' hu solve
  obtain ⟨A,hA⟩ := isCompact_univ.bddBelow_image hU.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hV.continuous.continuousOn
  refine ⟨u,v,max 1 (max (-A) B),hU,hV,zero_lt_one.trans_le (le_max_left _ _),
    fun x => ⟨?_,hun x,hvn x,?_⟩,hlu,huv'⟩
  · exact neg_le.mp ((neg_le_neg (hA (mem_image_of_mem _ (mem_univ x)))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hB (mem_image_of_mem _ (mem_univ x))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Levi.Dirichlet
