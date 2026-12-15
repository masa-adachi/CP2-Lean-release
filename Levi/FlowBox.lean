import Levi.Minimal
import Levi.Straighten

/-!
# Holomorphic flow boxes and locally straightened hypersurfaces

The regular locus is the union of sources of bidisk charts. Complex
analytic changes of coordinates are required on the overlaps, with the
second component locally factoring through the second coordinate. Neither
a global transverse first integral nor a real orientation is required.

A compact hypersurface locally defined by the imaginary part of a regular
holomorphic transverse function is proved to be saturated for the atlas
of Levi.Minimal. Membership propagates along a whole plaque by connectedness.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace Levi.FlowBox

/-- A normalized atlas on the regular part of the ambient space.
The complex structure near singular points is not specified. -/
structure Boxes (X I : Type*) [TopologicalSpace X] where
  e : I → PartialHomeomorph X (ℂ × ℂ)
  target : ∀ i, (e i).target =
    Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1
  hol : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    AnalyticAt ℂ (e j ∘ (e i).symm) (e i x)
  firstIntegral : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (e i x).2 ∧
      ∀ᶠ y in 𝓝 x, (e j y).2 = φ (e i y).2

namespace Boxes

variable {X I : Type*} [TopologicalSpace X] (B : Boxes X I)
  {x y : X} {i j : I} {K : Set X}

def t (i : I) : X → ℂ := Prod.snd ∘ B.e i

/-- The projections are open at every regular point in their domain. -/
theorem t_nhds (hx : x ∈ (B.e i).source) :
    map (B.t i) (𝓝 x) = 𝓝 (B.t i x) := by
  rw [t, ← map_map, (B.e i).map_nhds_eq hx, map_snd_nhds]
  rfl

/-- The abstract atlas is constructed from charts, including the openness
and plaque compatibility properties used by the compactness argument. -/
def atlas : Minimal.Atlas X I ℂ where
  U i := (B.e i).source
  coord := B.t
  open_domain i := (B.e i).open_source
  preimage_open i _ h := (B.e i).isOpen_inter_preimage (h.preimage continuous_snd)
  image_open i V h := by
    rw [t, Set.image_comp]
    exact isOpenMap_snd _ ((B.e i).isOpen_image_source_inter h)
  compatible i j x hi hj := by
    obtain ⟨φ, _, he⟩ := B.firstIntegral i j x hi hj
    obtain ⟨W, he', hW, hw⟩ := eventually_nhds_iff.1 he
    refine ⟨W ∩ ((B.e i).source ∩ (B.e j).source),
      hW.inter ((B.e i).open_source.inter (B.e j).open_source),
      ⟨hw, hi, hj⟩, inter_subset_right, ?_⟩
    rintro y ⟨hy, _⟩ hxy
    exact (he' y hy).trans ((congrArg φ hxy).trans (he' x hw).symm)

/-- The local transverse changes are invertible as holomorphic germs,
even though invertibility was not part of their definition. -/
theorem transition_regular (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source)
    {φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ (B.t i x))
    (he : ∀ᶠ y in 𝓝 x, B.t j y = φ (B.t i y)) :
    deriv φ (B.t i x) ≠ 0 := by
  obtain ⟨ψ, hψ, hrev⟩ := B.firstIntegral j i x hj hi
  have hinv : ψ ∘ φ =ᶠ[𝓝 (B.t i x)] id := by
    rw [← B.t_nhds hi, eventuallyEq_map]
    filter_upwards [he, hrev] with y hy hy'
    exact (congrArg ψ hy.symm).trans hy'.symm
  have hdψ : DifferentiableAt ℂ ψ (φ (B.t i x)) := by
    rw [← he.self_of_nhds]
    exact hψ.differentiableAt
  have heq := (hdψ.hasDerivAt.comp _ ha.differentiableAt.hasDerivAt).deriv.symm.trans
    (hinv.deriv_eq.trans (hasDerivAt_id _).deriv)
  intro hz
  simp [hz] at heq

/-- The plaque with fixed transverse coordinate tᵢ(x). -/
def plaque (i : I) (x : X) := {y | y ∈ (B.e i).source ∧ B.t i y = B.t i x}

/-- A full plaque is a continuous image of a connected disk. -/
theorem plaque_connected (hx : x ∈ (B.e i).source) :
    IsPreconnected (B.plaque i x) := by
  let P := Metric.ball (0 : ℂ) 1 ×ˢ ({B.t i x} : Set ℂ)
  have ht := (B.e i).map_source hx
  rw [B.target] at ht
  have hsub : P ⊆ (B.e i).target := by
    rw [B.target]
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change v = B.t i x at hv
    exact ⟨hu, hv.symm ▸ ht.2⟩
  have he : B.plaque i x = (B.e i).symm '' P := by
    ext y
    constructor
    · rintro ⟨hy, heq⟩
      have hy' := (B.e i).map_source hy
      rw [B.target] at hy'
      exact ⟨B.e i y, ⟨hy'.1, heq⟩, (B.e i).left_inv hy⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(B.e i).map_target (hsub hz), ?_⟩
      rw [t, Function.comp_apply, (B.e i).right_inv (hsub hz)]
      exact hz.2
  rw [he]
  have hP : IsPreconnected P :=
    (convex_ball (0 : ℂ) 1).isPreconnected.prod isPreconnected_singleton
  exact hP.image _ ((B.e i).continuousOn_symm.mono hsub)

/-- Local transverse normal form. In a regular flow box M is the zero
set of Im(φ ∘ tᵢ) near each of its points. This definition allows multiple
plaques per box and is independent of a choice of coorientation. -/
structure LeviFlat (M : Set X) : Prop where
  nonempty : M.Nonempty
  compact : IsCompact M
  local_form : ∀ x ∈ M, ∃ (i : I) (φ : ℂ → ℂ),
    x ∈ (B.e i).source ∧ AnalyticAt ℂ φ (B.t i x) ∧ deriv φ (B.t i x) ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ M ↔ (φ (B.t i y)).im = 0

variable {B}

theorem LeviFlat.regular (h : B.LeviFlat K) (hx : x ∈ K) : B.atlas.regular x := by
  obtain ⟨i, _, hi, _⟩ := h.local_form x hx
  exact ⟨i, hi⟩

/-- Recenter the local equation in any box using the analytic transition.
Its transverse derivative remains nonzero. -/
theorem LeviFlat.change (h : B.LeviFlat K) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (B.t i x) ∧ deriv φ (B.t i x) ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ K ↔ (φ (B.t i y)).im = 0 := by
  obtain ⟨j, ψ, hj, ha, hd, he⟩ := h.local_form x hx
  obtain ⟨φ, hφ, hφe⟩ := B.firstIntegral i j x hi hj
  change ∀ᶠ y in 𝓝 x, B.t j y = φ (B.t i y) at hφe
  have hx' := hφe.self_of_nhds
  rw [hx'] at ha hd
  refine ⟨ψ ∘ φ, ha.comp (f := φ) hφ, ?_, ?_⟩
  · rw [deriv_comp _ ha.differentiableAt hφ.differentiableAt]
    exact mul_ne_zero hd (B.transition_regular hi hj hφ hφe)
  · filter_upwards [he, hφe] with y hy hy'
    rwa [hy'] at hy

/-- Propagation along a single connected plaque. Local equations are
only used at points of K. Closedness is essential to this argument. -/
theorem LeviFlat.contains_plaque [T2Space X] (h : B.LeviFlat K)
    (hx : x ∈ K) (hi : x ∈ (B.e i).source) : B.plaque i x ⊆ K := by
  let P := B.plaque i x
  let U := (closure (P \ K))ᶜ
  have hop : P ∩ K ⊆ U := by
    rintro z ⟨⟨hz, heq⟩, hzK⟩ hc
    obtain ⟨φ, _, _, he⟩ := h.change hzK hz
    have hez := he.self_of_nhds.mp hzK
    obtain ⟨W, heW, hW, hzW⟩ := eventually_nhds_iff.1 he
    obtain ⟨w, hw, ⟨⟨_, hwx⟩, hn⟩⟩ := mem_closure_iff.mp hc W hW hzW
    exact hn ((heW w hw).2 (by rw [hwx, ← heq]; exact hez))
  have hk : P ∩ U ⊆ K := by
    rintro z ⟨hz, hu⟩
    by_contra hzK
    exact hu (subset_closure (show z ∈ P \ K from ⟨hz, hzK⟩))
  have hcover : P ⊆ U ∪ Kᶜ := by
    intro z hz
    by_cases hzk : z ∈ K
    · exact Or.inl (hop ⟨hz,hzk⟩)
    · exact Or.inr hzk
  have hdis : P ∩ (U ∩ Kᶜ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro z ⟨hz, hu, hn⟩
    exact hn (hk ⟨hz,hu⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp (B.plaque_connected hi)
      U Kᶜ isClosed_closure.isOpen_compl h.compact.isClosed.isOpen_compl hcover hdis with hl | hr
  · exact fun _ hz => hk ⟨hz,hl hz⟩
  · exact False.elim (hr ⟨hi, rfl⟩ hx)

theorem LeviFlat.saturated [T2Space X] (h : B.LeviFlat K) : B.atlas.Saturated K := by
  apply B.atlas.saturated_of_step
  rintro x y hx ⟨i, hi, hy, he⟩
  exact h.contains_plaque hx hi ⟨hy, he.symm⟩

theorem LeviFlat.regular_compact [T2Space X] (h : B.LeviFlat K) :
    B.atlas.RegularCompact K :=
  ⟨h.nonempty, h.compact, fun _ => h.regular, h.saturated⟩

theorem LeviFlat.minimal_subset [T2Space X] (h : B.LeviFlat K) :
    ∃ H ⊆ K, B.atlas.Exceptional H :=
  B.atlas.exists_exceptional h.regular_compact

/-- The normalized first integral maps neighborhoods onto neighborhoods. -/
theorem transverse_open {φ : ℂ → ℂ} (hi : x ∈ (B.e i).source)
    (ha : AnalyticAt ℂ φ (B.t i x)) (hd : deriv φ (B.t i x) ≠ 0) :
    map (φ ∘ B.t i) (𝓝 x) = 𝓝 (φ (B.t i x)) := by
  obtain ⟨p, hp⟩ := ha
  rw [hp.deriv] at hd
  rw [← map_map, B.t_nhds hi, hp.hasStrictDerivAt.map_nhds_eq hd]

/-- The hypersurface has empty interior. In a first integral coordinate
the image of an open neighborhood cannot be contained in the real line. -/
theorem LeviFlat.interior_empty (h : B.LeviFlat K) : interior K = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro x hx
  obtain ⟨i, φ, hi, ha, hd, he⟩ := h.local_form x (interior_subset hx)
  have hz := he.self_of_nhds.mp (interior_subset hx)
  have hreal : ∀ᶠ w in 𝓝 (φ (B.t i x)), w.im = 0 := by
    rw [← transverse_open hi ha hd, eventually_map]
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, he] with y hy hy' using hy'.mp hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hreal
  have hm : dist (φ (B.t i x) + (ε/2 : ℝ) * Complex.I) (φ (B.t i x)) < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hn := hball hm
  simp [hz] at hn
  linarith

/-- No transverse trace point is isolated, even for a Levi-flat that
contains compact leaves. -/
theorem LeviFlat.accumulates (h : B.LeviFlat K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) :
    B.atlas.coord i x ∈ closure (B.atlas.trace K i \ {B.atlas.coord i x}) := by
  apply B.atlas.accumulation_of_not_isolated
  rintro ⟨V, hV, hxV, hv⟩
  obtain ⟨φ, ha, hd, he⟩ := h.change hx hi
  have hz := he.self_of_nhds.mp hx
  have ho : B.atlas.U i ∩ B.atlas.coord i ⁻¹' V ∈ 𝓝 x :=
    (B.atlas.preimage_open i V hV).mem_nhds ⟨hi,hxV⟩
  have huniq : ∀ᶠ w in 𝓝 (φ (B.t i x)), w.im = 0 → w = φ (B.t i x) := by
    rw [← transverse_open hi ha hd, eventually_map]
    filter_upwards [ho, he] with y hy hy' hreal
    exact congrArg φ (hv (B.atlas.coord i y) hy.2 ⟨y, ⟨hy.1, hy'.mpr hreal⟩, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 huniq
  have hm : dist (φ (B.t i x) + (ε/2 : ℝ)) (φ (B.t i x)) < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hn := hball hm (by simp [hz])
  have heq := congrArg Complex.re hn
  simp at heq
  linarith

theorem LeviFlat.witness [T2Space X] (h : B.LeviFlat K) : B.atlas.Witness K := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨i,hi⟩ := h.regular hx
  exact ⟨h.regular_compact, h.interior_empty, x, hx, i, hi, h.accumulates hx hi⟩

/-- The geometric inputs for the last step of smooth regularity.
The transverse coordinate is translated to zero at x. The given family
of arcs is initially only tangent to the real line with quadratic error. -/
def ContractingAt (B : Boxes X I) (K : Set X) (x : X) : Prop :=
  ∃ (i : I) (c : Straighten.Chain) (Γ : ℕ → Set ℂ) (L : ℝ) (g : ℝ → ℂ),
    x ∈ (B.e i).source ∧
    (∀ᶠ y in 𝓝 x, y ∈ K ↔ B.t i y - B.t i x ∈ Γ 0) ∧
    (∀ n z, z ∈ Metric.ball 0 c.R → z ∈ Γ n → c.φ n z ∈ Γ (n+1)) ∧
    (∀ n z, z ∈ Metric.ball 0 c.R → z ∈ Γ n → |z.im| ≤ L * ‖z‖^2) ∧
    HasStrictDerivAt g 1 0 ∧ g 0 = 0 ∧ ∀ᶠ t in 𝓝 0, g t ∈ Γ 0

/-- A concrete connection to Part IV. Analyticity of the local defining
functions follows from contraction data, not an analytic arc hypothesis. -/
theorem of_contracting (hne : K.Nonempty) (hc : IsCompact K)
    (h : ∀ x ∈ K, B.ContractingAt K x) : B.LeviFlat K := by
  refine ⟨hne, hc, ?_⟩
  intro x hx
  obtain ⟨i, c, Γ, L, g, hi, he, hinv, hcontact, hg, hg0, hΓ⟩ := h x hx
  obtain ⟨F, ha, _, hd, hform⟩ := c.straighten hinv hcontact hg hg0 hΓ
  let u := fun z : ℂ => z - B.t i x
  have hu : AnalyticAt ℂ u (B.t i x) := analyticAt_id.sub analyticAt_const
  have hu0 : u (B.t i x) = 0 := sub_self _
  have hdu : HasDerivAt u 1 (B.t i x) := (hasDerivAt_id _).sub_const _
  refine ⟨i, F ∘ u, hi, ?_, ?_, ?_⟩
  · exact AnalyticAt.comp (f := u) (by rwa [hu0]) hu
  · have hdu' := hd.comp_of_eq (B.t i x) hdu hu0.symm
    rw [hdu'.deriv, one_mul]
    exact one_ne_zero
  · have ht : Tendsto (u ∘ B.t i) (𝓝 x) (𝓝 0) := by
      rw [Tendsto, ← map_map, B.t_nhds hi, ← hu0]
      exact hu.continuousAt
    filter_upwards [he, ht.eventually hform] with y hy hy' using hy.trans hy'

/-- In the actual bidisk, M has a holomorphic defining submersion ψ with
zero horizontal derivative. Its imaginary part cuts out the hypersurface. -/
theorem LeviFlat.chart_equation (h : B.LeviFlat K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (B.e i x) ∧
      deriv (fun w => ψ ((B.e i x).1, w)) (B.e i x).2 ≠ 0 ∧
      (∀ z w : ℂ, ψ (z,w) = ψ (0,w)) ∧
      ∀ᶠ p in 𝓝 (B.e i x), (B.e i).symm p ∈ K ↔ (ψ p).im = 0 := by
  obtain ⟨φ, ha, hd, he⟩ := h.change hx hi
  have hs : AnalyticAt ℂ (@Prod.snd ℂ ℂ) (B.e i x) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  refine ⟨φ ∘ Prod.snd, AnalyticAt.comp (f := Prod.snd) ha hs, hd,
    fun _ _ => rfl, ?_⟩
  rw [(B.e i).eventually_nhds _ hi]
  filter_upwards [he, (B.e i).eventually_left_inverse hi] with y hy hy'
  rw [hy']
  exact hy

end Boxes
end Levi.FlowBox
end
