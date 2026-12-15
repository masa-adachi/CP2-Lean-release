import Levi.PencilStraightening
import Levi.PencilArcLength
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Gluing the analytic arclength charts

At a common boundary point of two arclength coordinates, the derivative
quotient is real by taking secants along the boundary. Its modulus is one.
Analytic uniqueness then gives a real translation or reflection near
the boundary point. We glue both the positive height and the reduced
half-plane profile using a finite family of shrunk charts.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex Levi.Transverse
open scoped ContDiff

variable {D : Set ℂ} {p : ℂ} {P s t : ℂ → ℂ}

/-- The local boundary hypothesis in an ordinary analytic coordinate. -/
def StraightBoundary (D : Set ℂ) : Prop :=
  ∀ p ∈ frontier D, ∃ s : ℂ → ℂ, AnalyticAt ℂ s p ∧ deriv s p ≠ 0 ∧
    ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0

/-- No boundary point is isolated. This follows directly from a local
straightening and the inverse function theorem. -/
theorem StraightBoundary.accumulates (h : StraightBoundary D) (hp : p ∈ frontier D) :
    ∃ᶠ z in 𝓝[≠] p, z ∈ frontier D := by
  obtain ⟨s,hs,hn,he⟩ := h p hp
  have hi := he.self_of_nhds.mp hp
  have hstrict : HasStrictDerivAt s (deriv s p) p :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (hs.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
      hs.deriv.continuousAt
  intro hc
  have hw : ∀ᶠ z in 𝓝 (s p), z.im = 0 → z = s p := by
    rw [← hstrict.map_nhds_eq hn,eventually_map]
    filter_upwards [he,eventually_nhdsWithin_iff.mp hc] with z hz hu ha
    by_cases hzp : z = p
    · exact congrArg s hzp
    · exact (hu hzp (hz.mpr ha)).elim
  have ht : Tendsto (fun x : ℝ => s p + x) (𝓝[≠] 0) (𝓝 (s p)) := by
    simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
      |>.const_add (s p) |>.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨x,hx,hy⟩ := ((ht.eventually hw).and self_mem_nhdsWithin).exists
  have h0 : s p + x = s p := hx (by simp [hi])
  exact hy (by simpa using h0)

/-- A germ of an arclength coordinate. Its sign is left free. -/
structure ArcAt (D : Set ℂ) (s : ℂ → ℂ) (p : ℂ) : Prop where
  analytic : AnalyticAt ℂ s p
  edge : ∀ᶠ z in 𝓝 p, z ∈ frontier D → (s z).im = 0 ∧ ‖deriv s z‖ = 1
  side : ∀ᶠ z in 𝓝 p, z ∈ D → (s z).im ≠ 0

namespace ArcAt

theorem nearby (h : ArcAt D s p) : ∀ᶠ z in 𝓝 p, ArcAt D s z := by
  filter_upwards [h.analytic.eventually_analyticAt,h.edge.eventually_nhds,
    h.side.eventually_nhds] with z hz he hi using ⟨hz,he,hi⟩

private theorem ratio_real (hs : AnalyticAt ℂ s p) (ht : AnalyticAt ℂ t p) (hp : p ∈ frontier D)
    (h : ∃ᶠ z in 𝓝[≠] p, z ∈ frontier D) (hn : deriv t p ≠ 0)
    (h₀ : ∀ᶠ z in 𝓝 p, z ∈ frontier D → (s z).im = 0)
    (h₁ : ∀ᶠ z in 𝓝 p, z ∈ frontier D → (t z).im = 0) :
    (deriv s p / deriv t p).im = 0 := by
  have hs₀ := h₀.self_of_nhds hp
  have ht₀ := h₁.self_of_nhds hp
  have hq := (hasDerivAt_iff_tendsto_slope.mp hs.differentiableAt.hasDerivAt).div
    (hasDerivAt_iff_tendsto_slope.mp ht.differentiableAt.hasDerivAt) hn
  have hi : (deriv s p / deriv t p).im = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq (continuous_im.continuousAt.tendsto.comp hq)
      tendsto_const_nhds
    apply (h.and_eventually (((h₀.and h₁).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).mono
    rintro z ⟨hz,⟨h₁,h₂⟩,h₃⟩
    change (slope s p z / slope t p z).im = 0
    rw [slope_def_field,slope_def_field,div_div_div_cancel_right₀ (sub_ne_zero.mpr h₃)]
    simp [Complex.div_im,h₁ hz,h₂ hz,hs₀,ht₀]
  exact hi

private theorem tangent (hs : ArcAt D s p) (ht : ArcAt D t p) (hp : p ∈ frontier D)
    (h : ∃ᶠ z in 𝓝[≠] p, z ∈ frontier D) :
    deriv s p = deriv t p ∨ deriv s p = -deriv t p := by
  obtain ⟨_,hs₁⟩ := hs.edge.self_of_nhds hp
  obtain ⟨_,ht₁⟩ := ht.edge.self_of_nhds hp
  have hn : deriv t p ≠ 0 := norm_ne_zero_iff.mp (by rw [ht₁]; norm_num)
  have hi := ratio_real hs.analytic ht.analytic hp h hn
    (hs.edge.mono fun _ hz hw => (hz hw).1) (ht.edge.mono fun _ hz hw => (hz hw).1)
  have hsq : (deriv s p / deriv t p).re ^ 2 = 1 := by
    have hnorm : ‖deriv s p / deriv t p‖ ^ 2 = 1 := by rw [norm_div,ht₁,hs₁]; norm_num
    rw [Complex.sq_norm,Complex.normSq_apply,hi] at hnorm
    nlinarith
  rcases sq_eq_one_iff.mp hsq with h₁|h₁
  · left
    exact (div_eq_one_iff_eq hn).mp (Complex.ext h₁ hi)
  · right
    have hh : deriv s p / deriv t p = -1 := Complex.ext (by simpa using h₁) (by simpa using hi)
    simpa using (div_eq_iff hn).mp hh

private theorem translate (hs : AnalyticAt ℂ s p) (ht : AnalyticAt ℂ t p)
    (he : ∀ᶠ z in 𝓝 p, deriv s z = deriv t z) :
    ∀ᶠ z in 𝓝 p, s z = (s p - t p) + t z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (he.and (hs.eventually_analyticAt.and ht.eventually_analyticAt))
  have heq : EqOn s (fun z => (s p - t p) + t z) (ball p r) := by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball p r).isPreconnected
      (fun z hz => (h hz).2.1.differentiableAt.differentiableWithinAt)
      (fun z hz => (differentiableAt_const _ |>.add
        (h hz).2.2.differentiableAt).differentiableWithinAt) _ (mem_ball_self hr)
    · exact (sub_add_cancel _ _).symm
    · intro z hz
      rw [deriv_const_add]
      exact (h hz).1
  filter_upwards [ball_mem_nhds p hr] with z hz using heq hz

/-- Unit speed is enough to force the two arclength germs to have a
real translation or reflection as transition. -/
theorem transition (hs : ArcAt D s p) (ht : ArcAt D t p) (h : StraightBoundary D)
    (hp : p ∈ frontier D) :
    (∀ᶠ z in 𝓝 p, s z = (s p - t p) + t z) ∨
    (∀ᶠ z in 𝓝 p, s z = (s p - -t p) + -t z) := by
  have he : ∃ᶠ z in 𝓝[≠] p, deriv s z = deriv t z ∨ deriv s z = -deriv t z :=
    ((h.accumulates hp).and_eventually ((hs.nearby.and ht.nearby).filter_mono
      nhdsWithin_le_nhds)).mono (fun _ hz =>
        hz.2.1.tangent hz.2.2 hz.1 (h.accumulates hz.1))
  rcases frequently_or_distrib.mp he with h₁|h₂
  · exact Or.inl (translate hs.analytic ht.analytic
      ((hs.analytic.deriv.frequently_eq_iff_eventually_eq ht.analytic.deriv).mp h₁))
  · apply Or.inr
    apply translate hs.analytic ht.analytic.neg
    change ∀ᶠ z in 𝓝 p, deriv s z = deriv (fun z => -t z) z
    simpa only [deriv.neg,Pi.neg_apply] using
      (hs.analytic.deriv.frequently_eq_iff_eventually_eq ht.analytic.deriv.neg).mp h₂

end ArcAt

private def arcData (s P : ℂ → ℂ) (z : ℂ) : ℝ × ℝ :=
  (height (s z),straightProfile s P z)

private theorem arcData_neg (s P : ℂ → ℂ) :
    arcData (fun z => -s z) P = arcData s P := by
  funext z
  simp [arcData,straightProfile,deriv.neg,logHeight,height]

private theorem arcData_add {a : ℂ} (ha : a.im = 0)
    (he : s =ᶠ[𝓝 p] (fun z => a + t z)) :
    arcData s P =ᶠ[𝓝 p] arcData t P := by
  filter_upwards [he,he.deriv] with z hz hd
  simp only [arcData,straightProfile,logHeight,height,hz,hd,deriv_const_add,add_im,ha,zero_add]

private theorem arcData_agree (hs : ArcAt D s p) (ht : ArcAt D t p) (h : StraightBoundary D)
    (hp : p ∈ frontier D) : arcData s P =ᶠ[𝓝 p] arcData t P := by
  obtain ⟨ha,_⟩ := hs.edge.self_of_nhds hp
  obtain ⟨hb,_⟩ := ht.edge.self_of_nhds hp
  rcases hs.transition ht h hp with he|he
  · exact arcData_add (a := s p - t p) (by simp [ha,hb]) he
  · rw [← arcData_neg t P]
    exact arcData_add (a := s p - -t p) (by simp [ha,hb]) he

/-- Select local representatives on a finite closed refinement. Germ
agreement is only required at boundary points. -/
private theorem glue {X : Type*} [Inhabited X] (K : Set ℂ) (hc : IsCompact K)
    (u : K → ℂ → X) (V : K → Set ℂ) (hv : ∀ p : K, V p ∈ 𝓝 p.val)
    (ha : ∀ (p q : K), p.val ∈ V q → u q =ᶠ[𝓝 p.val] u p) :
    ∃ f : ℂ → X, ∀ p : K, f =ᶠ[𝓝 p.val] u p := by
  classical
  choose r hr hs using fun p : K => Metric.nhds_basis_closedBall.mem_iff.mp (hv p)
  let U := fun p : K => ball p.val (r p)
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let active (z : ℂ) (i : K) := i ∈ I ∧ z ∈ U i
  let f (z : ℂ) := if h : ∃ i, active z i then u h.choose z else default
  refine ⟨f,?_⟩
  intro p
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hI p.property)
  obtain ⟨hi',hi''⟩ := mem_iUnion.mp hi
  have hne : ∀ᶠ z in 𝓝 p.val, ∃ i, active z i := by
    filter_upwards [isOpen_ball.mem_nhds (show p.val ∈ ball i.val (r i) from hi'')]
      with z hz using ⟨i,hi',hz⟩
  have hchart : ∀ᶠ z in 𝓝 p.val, ∀ i ∈ I, z ∈ U i → u i z = u p z := by
    apply (eventually_all_finset I).mpr
    intro j _
    by_cases h : p.val ∈ closedBall j.val (r j)
    · exact (ha p j (hs j h)).mono fun _ hz _ => hz
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz hU
      exact (hz (ball_subset_closedBall hU)).elim
  filter_upwards [hne,hchart] with z hz h
  rw [show f z = u hz.choose z from dif_pos hz]
  exact h _ hz.choose_spec.1 hz.choose_spec.2

/-- The glued germs give precisely the profile and the positive height
needed for the collar cutoff. -/
theorem StraightBoundary.collar_of_arclength (h : StraightBoundary D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ha : ∀ w ∈ closure D, AnalyticAt ℂ P w) (hne : ∀ w ∈ frontier D, P w ≠ 0)
    (harc : ∀ p ∈ frontier D, ∃ s, ArcAt D s p) :
    ∃ g y, Nonempty (StraightCollar D P g y) ∧ ∀ p ∈ frontier D, ∀ s, ArcAt D s p →
      (y =ᶠ[𝓝 p] fun z => height (s z)) ∧ (g =ᶠ[𝓝 p] straightProfile s P) := by
  have hc : IsCompact (frontier D) := hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  choose v hv using fun p : frontier D => harc p.val p.property
  obtain ⟨F,hF⟩ := glue _ hc (fun p => arcData (v p) P)
    (fun p => {z | ArcAt D (v p) z}) (fun p => (hv p).nearby)
    (fun p _ hz => arcData_agree hz (hv p) h p.property)
  let y := fun z => (F z).1
  let g := fun z => (F z).2
  have hpair (p) (hp : p ∈ frontier D) (s) (hs : ArcAt D s p) :
      (y =ᶠ[𝓝 p] fun z => height (s z)) ∧ (g =ᶠ[𝓝 p] straightProfile s P) := by
    have he := (hF ⟨p,hp⟩).trans (arcData_agree (hv _) hs h hp)
    exact ⟨he.mono fun _ hz => congrArg Prod.fst hz,he.mono fun _ hz => congrArg Prod.snd hz⟩
  let S := {w | w ∈ D → ∃ s : ℂ → ℂ, AnalyticAt ℂ s w ∧ 0 < (s w).im ∧
    deriv s w ≠ 0 ∧ P w ≠ 0 ∧ (y =ᶠ[𝓝 w] fun z => (s z).im) ∧
      (g =ᶠ[𝓝 w] straightProfile s P)}
  have hS (p) (hp : p ∈ frontier D) : p ∈ interior S := by
    obtain ⟨s,hs⟩ := harc p hp
    obtain ⟨hy,hg⟩ := hpair p hp s hs
    have hn : deriv s p ≠ 0 := norm_ne_zero_iff.mp (by
      rw [(hs.edge.self_of_nhds hp).2]; norm_num)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs.nearby,hy.eventuallyEq_nhds,hg.eventuallyEq_nhds,
      hs.analytic.deriv.continuousAt.eventually_ne hn,
      (ha p (frontier_subset_closure hp)).continuousAt.eventually_ne (hne p hp)]
        with w hw h₁ h₂ h₃ h₄ hd
    have hx : ContinuousAt (fun z => (s z).im) w := continuous_im.continuousAt.comp hw.analytic.continuousAt
    rcases lt_or_gt_of_ne (hw.side.self_of_nhds hd) with ht|ht
    · refine ⟨fun z => -s z,hw.analytic.neg,by simpa,
        by rw [deriv.neg]; exact neg_ne_zero.mpr h₃,h₄,?_,?_⟩
      · filter_upwards [h₁,hx.eventually (gt_mem_nhds ht)] with z hz hz'
        rw [hz,height,abs_of_neg hz',neg_im]
      · filter_upwards [h₂] with z hz
        exact hz.trans (congrArg Prod.snd (congrFun (arcData_neg s P).symm z))
    · refine ⟨s,hw.analytic,ht,h₃,h₄,?_,h₂⟩
      filter_upwards [h₁,hx.eventually (lt_mem_nhds ht)] with z hz hz'
      rw [hz,height,abs_of_pos hz']
  have hi : closure D \ interior S ⊆ D := by
    intro w hw
    exact of_not_not fun hwd => hw.2 (hS w ((ho.frontier_eq).symm ▸ (show w ∈ closure D \ D from ⟨hw.1,hwd⟩)))
  refine ⟨g,y,⟨⟨_,hb.isCompact_closure.diff isOpen_interior,hi,?_,?_⟩⟩,hpair⟩
  · intro p hp
    obtain ⟨s,hs⟩ := harc p hp
    have hs' : ContinuousAt (fun z => (s z).im) p := continuous_im.continuousAt.comp hs.analytic.continuousAt
    have ht := (hs'.abs.tendsto).mono_left
      (nhdsWithin_le_nhds (s := D))
    rw [(hs.edge.self_of_nhds hp).1,abs_zero] at ht
    exact ht.congr' ((hpair p hp s hs).1.symm.filter_mono nhdsWithin_le_nhds)
  · intro w hw hK
    have hI : w ∈ interior S := of_not_not fun hn => hK ⟨subset_closure hw,hn⟩
    exact (show w ∈ S from interior_subset hI) hw

private theorem strict (hs : AnalyticAt ℂ s p) : HasStrictDerivAt s (deriv s p) p :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (hs.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
    hs.deriv.continuousAt

/-- The moving secant with both ends converging to the same point. -/
private theorem secant {a : ℂ → ℂ} (hs : AnalyticAt ℂ s p)
    (ht : Tendsto a (𝓝[D] p) (𝓝 p)) (hn : ∀ᶠ z in 𝓝[D] p, z ≠ a z) :
    Tendsto (fun z => (s z - s (a z)) / (z - a z)) (𝓝[D] p) (𝓝 (deriv s p)) := by
  have ho := (strict hs).hasStrictFDerivAt.isLittleO
  have h := ho.tendsto_div_nhds_zero.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht)
  have he : Tendsto (fun z => (s z - s (a z) - (z - a z) * deriv s p) / (z - a z))
      (𝓝[D] p) (𝓝 0) := h
  rw [← tendsto_sub_nhds_zero_iff]
  apply he.congr'
  filter_upwards [hn] with z hz
  rw [sub_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]

/-- Project a nearby interior point onto the real line of the coordinate s,
and return the projection to the original chart. -/
private theorem projection (ho : IsOpen D) (hp : p ∈ frontier D)
    (hs : AnalyticAt ℂ s p) (hn : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0) :
    ∃ a : ℂ → ℂ, Tendsto a (𝓝[D] p) (𝓝 p) ∧
      ∀ᶠ z in 𝓝[D] p, z ≠ a z ∧ a z ∈ frontier D ∧ s (a z) = ((s z).re : ℂ) := by
  have hi := (strict hs).hasStrictFDerivAt_equiv hn
  let b := (strict hs).localInverse s (deriv s p) p hn
  have hb : AnalyticAt ℂ b (s p) :=
    (hi.toPartialHomeomorph s).analyticAt_symm' hi.mem_toPartialHomeomorph_source hs
      hi.hasFDerivAt.fderiv
  have hbp : b (s p) = p := hi.localInverse_apply_image
  have hir : ∀ᶠ y in 𝓝 (s p), s (b y) = y := hi.eventually_right_inverse
  let a := fun z => b ((s z).re)
  have ht : Tendsto (fun z => ((s z).re : ℂ)) (𝓝[D] p) (𝓝 (s p)) := by
    have hr : ((s p).re : ℂ) = s p := Complex.ext rfl (he.self_of_nhds.mp hp).symm
    have h := continuous_ofReal.continuousAt.tendsto.comp
      (continuous_re.continuousAt.tendsto.comp hs.continuousAt.tendsto)
    rw [hr] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ha : Tendsto a (𝓝[D] p) (𝓝 p) := by
    have H := hb.continuousAt.tendsto.comp ht
    rw [hbp] at H
    exact H
  refine ⟨a,ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha.eventually he,ht.eventually hir] with z hz he' hir'
  have ha' : a z ∈ frontier D := he'.mpr (by unfold a; rw [hir']; simp)
  exact ⟨fun h => (ho.frontier_eq ▸ ha' : a z ∈ closure D \ D).2 (h ▸ hz),ha',hir'⟩

/-- Normal distance transforms by the absolute derivative, even on paths
which approach tangentially. The strict derivative controls the two ends
of each secant simultaneously. -/
theorem StraightBoundary.height_ratio (h : StraightBoundary D) (ho : IsOpen D)
    (hp : p ∈ frontier D) (hs : AnalyticAt ℂ s p) (hn : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0)
    (ht : ArcAt D t p) :
    Tendsto (fun z => height (t z) / height (s z)) (𝓝[D] p)
      (𝓝 (‖deriv t p‖ / ‖deriv s p‖)) := by
  obtain ⟨a,ha,hb⟩ := projection ho hp hs hn he
  have hn' := hb.mono (fun _ h => h.1)
  have hr := (secant ht.analytic ha hn').div (secant hs ha hn') hn
  have hi := ArcAt.ratio_real ht.analytic hs hp (h.accumulates hp) hn
    (ht.edge.mono fun _ hz hw => (hz hw).1) (he.mono fun _ hz => hz.mp)
  have hr' : |(deriv t p / deriv s p).re| = ‖deriv t p‖ / ‖deriv s p‖ := by
    rw [← norm_div,← Real.norm_eq_abs,← Complex.norm_real]
    exact congrArg norm (Complex.ext rfl hi.symm)
  rw [← hr']
  apply (continuous_re.continuousAt.tendsto.comp hr).abs.congr'
  filter_upwards [hb,ha.eventually ht.edge,self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds]
    with z hz h₁ hd he'
  obtain ⟨h₂,h₃,h₄⟩ := hz
  have hnz : (s z).im ≠ 0 := fun heq =>
    (ho.frontier_eq ▸ he'.mpr heq : z ∈ closure D \ D).2 hd
  change |(( (t z - t (a z)) / (z - a z)) / ((s z - s (a z)) / (z - a z))).re| = _
  rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr h₂),h₄,Complex.div_re,
    Complex.normSq_apply,sub_re,sub_im,sub_re,sub_im,ofReal_re,ofReal_im,(h₁ h₃).1,
    sub_self,sub_zero,sub_zero,mul_zero,zero_mul,zero_add,zero_div,zero_add]
  rw [height,height,← abs_div]
  congr 1
  field_simp
  ring

/-- The profile in an arclength chart and the profile in any other
analytic straightening differ by a function tending to zero. -/
theorem StraightBoundary.profile_diff (h : StraightBoundary D) (ho : IsOpen D)
    (hp : p ∈ frontier D) (hs : AnalyticAt ℂ s p) (hn : deriv s p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0)
    (ht : ArcAt D t p) (P : ℂ → ℂ) :
    Tendsto (fun z => straightProfile t P z - straightProfile s P z) (𝓝[D] p) (𝓝 0) := by
  have hnt : deriv t p ≠ 0 := norm_ne_zero_iff.mp (by rw [(ht.edge.self_of_nhds hp).2]; norm_num)
  have hx := (h.height_ratio ho hp hs hn he ht).log
    (div_ne_zero (norm_ne_zero_iff.mpr hnt) (norm_ne_zero_iff.mpr hn))
  have hy := ((ht.analytic.deriv.continuousAt.norm.tendsto.div
    hs.deriv.continuousAt.norm.tendsto (norm_ne_zero_iff.mpr hn)).log
      (div_ne_zero (norm_ne_zero_iff.mpr hnt) (norm_ne_zero_iff.mpr hn))).mono_left
        (nhdsWithin_le_nhds (s := D))
  have hu := hy.sub hx
  rw [sub_self] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    ht.side.filter_mono nhdsWithin_le_nhds,
    (ht.analytic.deriv.continuousAt.eventually_ne hnt).filter_mono nhdsWithin_le_nhds,
    (hs.deriv.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with z hz he' ht' h₁ h₂
  have h₃ : height (t z) ≠ 0 := (abs_pos.mpr (ht' hz)).ne'
  have h₄ : height (s z) ≠ 0 := (abs_pos.mpr (show (s z).im ≠ 0 from
    fun heq => (ho.frontier_eq ▸ he'.mpr heq : z ∈ closure D \ D).2 hz)).ne'
  simp only [Pi.div_apply,straightProfile,logHeight,Real.log_div (norm_ne_zero_iff.mpr h₁)
    (norm_ne_zero_iff.mpr h₂),Real.log_div h₃ h₄,Real.log_mul two_ne_zero h₃,Real.log_mul two_ne_zero h₄]
  ring

/-- Smooth reduced metric with the prescribed boundary trace in *every*
straightening, including the possibility that its imaginary part is
negative on the given component. -/
structure FiberSolution (D : Set ℂ) (P : ℂ → ℂ) (H : ℂ → ℝ) : Prop where
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ H z
  equation : ∀ z ∈ D, planarLap H z = 4 * ‖P z‖^2 * Real.exp (2 * H z)
  trace : ∀ p ∈ frontier D, ∀ s : ℂ → ℂ, AnalyticAt ℂ s p → deriv s p ≠ 0 →
    (∀ᶠ z in 𝓝 p, z ∈ frontier D ↔ (s z).im = 0) →
    Tendsto (fun z => H z - straightProfile s P z) (𝓝[D] p) (𝓝 0)

theorem FiberSolution.unique {H J : ℂ → ℝ} (hH : FiberSolution D P H)
    (hJ : FiberSolution D P J) (h : StraightBoundary D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) : EqOn H J D := by
  apply cone_unique ho hb hH.smooth hJ.smooth hH.equation hJ.equation
  intro p hp
  obtain ⟨s,hs,hn,he⟩ := h p hp
  simpa only [sub_zero,sub_sub_sub_cancel_right] using
    (hH.trace p hp s hs hn he).sub (hJ.trace p hp s hs hn he)

/-- Existence and the uniform first-order bound in all normalized charts. -/
theorem StraightBoundary.solve_of_arclength (h : StraightBoundary D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ha : ∀ w ∈ closure D, AnalyticAt ℂ P w) (hne : ∀ w ∈ frontier D, P w ≠ 0)
    (harc : ∀ p ∈ frontier D, ∃ s, ArcAt D s p) :
    ∃ g H, ReducedSolution D P g H ∧ FiberSolution D P H ∧
      (∀ J, ReducedSolution D P g J → EqOn H J D) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ frontier D, ∀ s, ArcAt D s p →
        (g =ᶠ[𝓝 p] straightProfile s P) ∧
        ∀ᶠ z in 𝓝[D] p, |H z - straightProfile s P z| ≤ b * height (s z) := by
  obtain ⟨g,y,⟨C⟩,hG⟩ := h.collar_of_arclength ho hb ha hne harc
  obtain ⟨H,hH,⟨b,hb',h₁⟩,h₂⟩ := C.solve ho hb (fun z hz => ha _ (subset_closure hz))
  refine ⟨g,H,hH,⟨hH.smooth,hH.equation,?_⟩,h₂,b,hb',?_⟩
  · intro p hp s hs hn he
    obtain ⟨t,ht⟩ := harc p hp
    have H₀ := (hH.trace p hp).add (h.profile_diff ho hp hs hn he ht P)
    rw [add_zero] at H₀
    apply H₀.congr'
    filter_upwards [(hG p hp t ht).2.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz,sub_add_sub_cancel]
  · intro p hp s hs
    obtain ⟨hy,hg⟩ := hG p hp s hs
    refine ⟨hg,?_⟩
    filter_upwards [h₁ p hp,hg.filter_mono nhdsWithin_le_nhds,
      hy.filter_mono nhdsWithin_le_nhds] with z hz hg' hy'
    rwa [hg',hy'] at hz

/-- Normalize a local straightening to unit boundary speed. -/
theorem StraightBoundary.arclength (h : StraightBoundary D) (ho : IsOpen D)
    (p : ℂ) (hp : p ∈ frontier D) : ∃ s, ArcAt D s p := by
  obtain ⟨v,hv,hd,he⟩ := h _ hp
  obtain ⟨s,hs,hedge,hside⟩ := arclength_straightening ho hp hv hd
    (he.self_of_nhds.mp hp) he
  exact ⟨s,hs,hedge,hside⟩

/-- The solution referred to a single global boundary profile, obtained
solely from the ordinary analytic boundary hypothesis. -/
theorem StraightBoundary.solve (h : StraightBoundary D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (ha : ∀ w ∈ closure D, AnalyticAt ℂ P w)
    (hne : ∀ w ∈ frontier D, P w ≠ 0) :
    ∃ g H, ReducedSolution D P g H ∧ (∀ J, ReducedSolution D P g J → EqOn H J D) ∧
      ∀ p ∈ frontier D, ∃ s, AnalyticAt ℂ s p ∧ deriv s p ≠ 0 ∧
        (∀ᶠ z in 𝓝[D] p, g z = straightProfile s P z) := by
  obtain ⟨g,H,hH,_,hu,_,_,he⟩ := h.solve_of_arclength ho hb ha hne (h.arclength ho)
  refine ⟨g,H,hH,hu,?_⟩
  intro p hp
  obtain ⟨s,hs⟩ := h.arclength ho p hp
  exact ⟨s,hs.analytic,norm_ne_zero_iff.mp (by rw [(hs.edge.self_of_nhds hp).2]; norm_num),
    (he _ hp _ hs).1.filter_mono nhdsWithin_le_nhds⟩

/-- The fiber metric of Section 2. The bounded open domain needs only
local analytic straightenings. The coefficient may have arbitrary
interior zeros. The uniform linear error estimate is in arclength
coordinates and the limiting trace holds in all straight coordinates. -/
theorem StraightBoundary.solve_all (h : StraightBoundary D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (ha : ∀ w ∈ closure D, AnalyticAt ℂ P w)
    (hne : ∀ w ∈ frontier D, P w ≠ 0) :
    ∃ H, FiberSolution D P H ∧ (∀ J, FiberSolution D P J → EqOn H J D) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ frontier D, ∀ s, ArcAt D s p →
        ∀ᶠ z in 𝓝[D] p, |H z - straightProfile s P z| ≤ b * height (s z) := by
  obtain ⟨_,H,_,hH,_,b,hb',he⟩ := h.solve_of_arclength ho hb ha hne (h.arclength ho)
  exact ⟨H,hH,fun _ hJ => hH.unique hJ h ho hb,b,hb',fun _ hp _ hs => (he _ hp _ hs).2⟩

end Levi.ConePencil
