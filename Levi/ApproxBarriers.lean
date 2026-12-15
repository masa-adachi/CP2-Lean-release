import Levi.LowerBarrier

/-!
# Barriers from uniform approximation of the Poisson equation

The two forcings in Proposition 4.2 leave enough room for a residual
of size at most one half. For the lower barrier we use half of the
available ratio. For the upper barrier we estimate the ratio of
the corrected source plus one to the exponential coefficient.
-/

noncomputable section
namespace Levi.Dirichlet
open Filter Function MeasureTheory Set
open scoped Topology Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [MeasurableSpace X]
    {μ : Measure X} {K : Set X}

/-- Smooth mean-zero sources have arbitrarily accurate smooth solutions
with a uniform residual estimate valid for every constant shift. -/
def ApproxPoisson (I : ModelWithCorners ℝ V H) (μ : Measure X)
    (Δ : (X → ℝ) → X → ℝ) : Prop :=
  ∀ h : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ h → (∫ x, h x ∂μ) = 0 →
    ∀ ε : ℝ, 0 < ε → ∃ ψ : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      ∀ (C : ℝ) (x : X), |Δ (fun y => ψ y - C) x + h x| < ε

theorem PoissonSolver.approx {Δ : (X → ℝ) → X → ℝ} (solve : PoissonSolver I μ Δ) :
    ApproxPoisson I μ Δ := by
  intro h hh hm ε hε
  obtain ⟨ψ,hψ,hΔ⟩ := solve h hh hm
  exact ⟨ψ,hψ,fun C x => by simpa [hΔ] using hε⟩

variable [FiniteDimensional ℝ V] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- Halving the allowable lower exponential leaves half a unit of slack
because the corrected source is everywhere at least one. -/
theorem lower_barrier_approx {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hnear : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → E x ≤ 2 * Q x)
    (hinf : ¬ IntegrableOn Q Kᶜ μ) (hvol : 0 < μ.real univ)
    (solve : ApproxPoisson I μ Δ) :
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
  obtain ⟨ψ,hψ,hΔ⟩ := solve h hh hm (1/2) (by norm_num)
  obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image hψ.continuous.continuousOn
  let C := max D (D - Real.log (δ/2) / 2)
  have htop (x : X) : ψ x ≤ D := hD (mem_image_of_mem _ (mem_univ x))
  refine ⟨fun x => ψ x - C,fun x => (hψ x).sub (contMDiffAt_const (c := C)),
    fun x => sub_nonpos.mpr ((htop x).trans (le_max_left _ _)),?_⟩
  intro x hx
  have hG : Real.exp (2 * (ψ x - C)) ≤ δ/2 := by
    apply (Real.le_log_iff_exp_le (half_pos hδ)).mp
    unfold C
    linarith only [htop x,le_max_right D (D - Real.log (δ/2) / 2)]
  have hl := mul_le_mul_of_nonneg_left hG (he x hx)
  linarith only [hl,hd x hx,hp x hx,(abs_lt.mp (hΔ C x)).1]

section Upper
omit [SecondCountableTopology X]
variable [μ.IsOpenPosMeasure] {S : Set X}

/-- On the zero set of E the corrected source is exactly minus one.
Everywhere else we absorb the extra unit into a uniform ratio bound. -/
theorem upper_barrier_approx {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hS : IsClosed S) (hd : Disjoint K S) (hne : (K ∪ S)ᶜ.Nonempty)
    (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hp : ∀ x ∈ (K ∪ S)ᶜ, 0 < E x)
    (hnear : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → Q x + 1 ≤ 2 * E x)
    (solve : ApproxPoisson I μ Δ) :
    ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, 0 ≤ u x) ∧
      ∀ x ∈ Kᶜ, Δ u x + Q x - E x * Real.exp (2 * u x) ≤ 0 := by
  obtain ⟨h,hh,hz,ho,hm⟩ := smooth_upper_forcing (μ := μ) hK hS hd hne hs
  have hq : ContinuousOn Q Kᶜ := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  have sub : (K ∪ S)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr subset_union_left
  have hcont : ContinuousOn (fun x => (Q x + 1 - h x) / E x) (K ∪ S)ᶜ :=
    (((hq.add continuousOn_const).sub hh.continuous.continuousOn).mono sub).div
      (hc.mono sub) fun x hx => (hp x hx).ne'
  have heb : ∀ᶠ x in 𝓝ˢ (K ∪ S), x ∈ (K ∪ S)ᶜ → (Q x + 1 - h x) / E x ≤ 2 := by
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hz,hnear] with x h1 h2 hx
      exact (div_le_iff₀ (hp x hx)).mpr (by rw [h1,sub_zero]; exact h2 (sub hx))
    · filter_upwards [ho] with x h1 hx
      exact (div_le_iff₀ (hp x hx)).mpr (by linarith only [h1,hp x hx])
  obtain ⟨B,hB,hg⟩ := bound_from_collar hcont heb
  obtain ⟨ψ,hψ,hΔ⟩ := solve h hh hm (1/2) (by norm_num)
  obtain ⟨D,hD⟩ := isCompact_univ.bddBelow_image hψ.continuous.continuousOn
  let C := min D (D - Real.log B / 2)
  have hbot (x : X) : D ≤ ψ x := hD (mem_image_of_mem _ (mem_univ x))
  refine ⟨fun x => ψ x - C,fun x => (hψ x).sub (contMDiffAt_const (c := C)),
    fun x => sub_nonneg.mpr ((min_le_left _ _).trans (hbot x)),?_⟩
  intro x hx
  have hres := (abs_lt.mp (hΔ C x)).2
  by_cases hx' : x ∈ S
  · have ht := mul_nonneg (he x hx) (Real.exp_pos (2 * (ψ x - C))).le
    linarith only [ho.self_of_nhdsSet x hx',ht,hres]
  have hxs : x ∈ (K ∪ S)ᶜ := fun h => h.elim hx hx'
  have hG : B ≤ Real.exp (2 * (ψ x - C)) := by
    apply (Real.log_le_iff_le_exp hB).mp
    unfold C
    linarith only [hbot x,min_le_right D (D - Real.log B / 2)]
  have hratio := (div_le_iff₀ (hp x hxs)).mp (hg x hxs)
  linarith only [hratio,hres,mul_le_mul_of_nonneg_left hG (he x hx)]

end Upper

/-- Proposition 4.2 with uniformly small errors in the linear solves. -/
theorem paired_barriers_approx [μ.IsOpenPosMeasure] {Q E : X → ℝ} {Δ : (X → ℝ) → X → ℝ}
    (hK : IsClosed K) (hs : ∀ x ∈ Kᶜ, ContMDiffAt I 𝓘(ℝ) ∞ Q x)
    (hc : ContinuousOn E Kᶜ) (he : ∀ x ∈ Kᶜ, 0 ≤ E x)
    (hg : Tendsto E (𝓝ˢ K ⊓ 𝓟 Kᶜ) atTop)
    (hr : Tendsto (fun x => Q x / E x) (𝓝ˢ K ⊓ 𝓟 Kᶜ) (𝓝 1))
    (hinf : ¬ IntegrableOn Q Kᶜ μ) (solve : ApproxPoisson I μ Δ) :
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
  have hu : ∀ᶠ x in 𝓝ˢ K, x ∈ Kᶜ → Q x + 1 ≤ 2 * E x := by
    apply eventually_inf_principal.mp
    filter_upwards [hg.eventually (eventually_gt_atTop 2),
      hr.eventually (gt_mem_nhds (show (1:ℝ) < 3/2 by norm_num))] with x h1 h2
    have hpos : 0 < E x := by linarith
    linarith only [h1,(div_lt_iff₀ hpos).mp h2]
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
  obtain ⟨u,hU,hun,hlu⟩ := lower_barrier_approx hK hs hc he hl hinf huv solve
  obtain ⟨v,hV,hvn,huv'⟩ := upper_barrier_approx hK ho.isClosed_compl hdisj hne hs hc he he' hu solve
  obtain ⟨A,hA⟩ := isCompact_univ.bddBelow_image hU.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hV.continuous.continuousOn
  refine ⟨u,v,max 1 (max (-A) B),hU,hV,zero_lt_one.trans_le (le_max_left _ _),
    fun x => ⟨?_,hun x,hvn x,?_⟩,hlu,huv'⟩
  · exact neg_le.mp ((neg_le_neg (hA (mem_image_of_mem _ (mem_univ x)))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hB (mem_image_of_mem _ (mem_univ x))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Levi.Dirichlet
