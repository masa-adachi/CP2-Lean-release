import Levi.PencilReference
import Levi.PencilSlices

/-!
# Slicing a straightened real boundary

The inverse of each straightening maps a short real segment onto an
analytic arc covering the nearby boundary. A finite subcover supplies
the axis-slice hypothesis for Green's formula on a bounded piece.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex

variable {D : Set ℂ}

/-- A neighborhood of a boundary point is covered along the boundary
by a single real analytic arc on the unit interval. -/
theorem StraightBoundary.local_arc (h : StraightBoundary D) {p : ℂ} (hp : p ∈ frontier D) :
    ∃ γ : ℝ → ℂ, AnalyticOnNhd ℝ γ (Icc 0 1) ∧
      ∀ᶠ z in 𝓝 p, z ∈ frontier D → z ∈ γ '' Icc 0 1 := by
  obtain ⟨s,hs,hn,he⟩ := h p hp
  have hd : HasStrictDerivAt s (deriv s p) p :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (hs.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
      hs.deriv.continuousAt
  have hi := hd.hasStrictFDerivAt_equiv hn
  let b := hd.localInverse s (deriv s p) p hn
  have hb : AnalyticAt ℂ b (s p) :=
    (hi.toPartialHomeomorph s).analyticAt_symm' hi.mem_toPartialHomeomorph_source
      hs hi.hasFDerivAt.fderiv
  have hl : ∀ᶠ z in 𝓝 p, b (s z) = z := hi.eventually_left_inverse
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hb.eventually_analyticAt
  let c : ℝ → ℂ := fun t => s p + ofReal (r * (t - 1/2))
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) : c t ∈ ball (s p) r := by
    rw [mem_ball,dist_eq_norm]
    unfold c
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  refine ⟨b ∘ c,fun t ht => ?_,?_⟩
  · have hc' : AnalyticAt ℝ c t := analyticAt_const.add
      ((ofRealCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
    have hb' : AnalyticAt ℂ b (c t) := ha (hc t ht)
    exact (show AnalyticAt ℝ b (c t) from hb'.restrictScalars).comp hc'
  have ht : Tendsto (fun z => (s z).re - (s p).re) (𝓝 p) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_re.tendsto _).comp hs.continuousAt.tendsto).sub_const (s p).re
  filter_upwards [hl,he,ht.eventually (ball_mem_nhds (0:ℝ) (half_pos hr))] with z hz he' hv hf
  have hv' : |(s z).re - (s p).re| < r / 2 := by simpa [Real.dist_eq] using hv
  let t := ((s z).re - (s p).re) / r + 1/2
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    have hu := (div_lt_iff₀ hr).mpr (show (s z).re - (s p).re < 1/2 * r by
      linarith [(abs_lt.mp hv').2])
    have hw := (lt_div_iff₀ hr).mpr (show -(1/2) * r < (s z).re - (s p).re by
      linarith [(abs_lt.mp hv').1])
    unfold t
    exact ⟨by linarith,by linarith⟩
  have heq : c t = s z := by
    unfold c t
    rw [add_sub_cancel_right,mul_div_cancel₀ _ hr.ne']
    exact Complex.ext (by simp) (by simp [he.self_of_nhds.mp hp,he'.mp hf])
  exact ⟨t,ht',by rw [Function.comp_apply,heq,hz]⟩

/-- The slicing condition follows directly from local straightening
on a bounded piece. No separately chosen arc parametrizations are needed. -/
theorem StraightBoundary.sliced (h : StraightBoundary D) (hb : Bornology.IsBounded D) :
    Sliced (frontier D) := by
  classical
  choose! γ hγ hloc using fun p (hp : p ∈ frontier D) => h.local_arc hp
  let U := fun p => {z | z ∈ frontier D → z ∈ γ p '' Icc 0 1}
  have hk := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨T,ht,hs⟩ := hk.elim_nhds_subcover U (fun p hp => hloc p hp)
  apply Sliced.of_arcs (γ := fun p : T => γ p.val) (fun p => hγ _ (ht _ p.property))
  intro z hz
  obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion.mpr ⟨⟨p,hp⟩,hu hz⟩

end Levi.ConePencil
