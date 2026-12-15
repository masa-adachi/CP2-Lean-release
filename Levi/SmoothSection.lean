import Levi.SmoothDiscs
import Levi.CountableSection

/-!
# Local projections of projective sections of a smooth Levi-flat

A section through the center of a foliated chart either contains the
central plaque germ or has zeros on every sufficiently close plaque,
in every prescribed neighborhood. Thus it projects onto an interval in
a local smooth real coordinate. No extension off the hypersurface is used.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric

namespace SmoothPatch

private theorem minimum_on_disc {x : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f x‖ < ‖f z‖) : ∃ z ∈ closedBall x r, f z = 0 := by
  by_contra hn
  have hz : ∀ z ∈ closedBall x r, f z ≠ 0 := fun z h h' => hn ⟨z,h,h'⟩
  have hi : DiffContOnCl ℂ (fun z => (f z)⁻¹) (ball x r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hd.inv hz
  obtain ⟨z,hz',hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨x,mem_ball_self hr⟩ hi
  rw [frontier_ball _ hr.ne'] at hz'
  rw [closure_ball _ hr.ne'] at hm
  have hx := mem_closedBall_self (x := x) hr.le
  have he : ‖(f x)⁻¹‖ ≤ ‖(f z)⁻¹‖ := hm hx
  rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hz x hx))
    (norm_pos_iff.mpr (hz z (sphere_subset_closedBall hz')))] at he
  exact not_le_of_gt (hb z hz') he

/-- Persistence for a real parameter. Differentiability is required
only along plaques. -/
private theorem zero_nearby {f : ℂ × ℝ → ℂ} {A : Set (ℂ × ℝ)}
    (hd : ∀ᶠ u in 𝓝 (0 : ℂ × ℝ),
      ContinuousAt f u ∧ DifferentiableAt ℂ (fun z => f (z,u.2)) u.1)
    (ha : A ∈ 𝓝 0) (hz : f 0 = 0)
    (hi : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (z,0) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ z : ℂ, (z,t) ∈ A ∧ f (z,t) = 0 := by
  have hs : ∀ᶠ u : ℂ × ℝ in 𝓝 0, u.1 ≠ 0 → f (u.1,0) ≠ 0 :=
    (show ContinuousAt (Prod.fst : ℂ × ℝ → ℂ) 0 from continuousAt_fst).tendsto.eventually (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (hs.and (eventually_mem_set.mpr ha)))
  let D := closedBall (0 : ℂ) (r/2)
  have hr' := half_pos hr
  have hbox (z : ℂ) (hz' : z ∈ D) (t : ℝ) (ht : t ∈ ball 0 r) :
      (ContinuousAt f (z,t) ∧ DifferentiableAt ℂ (fun w => f (w,t)) z) ∧
      (z ≠ 0 → f (z,0) ≠ 0) ∧ (z,t) ∈ A := by
    apply hball
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨closedBall_subset_ball (half_lt_self hr) hz',ht⟩
  let U := {u : ℂ × ℝ | ‖f (0,u.2)‖ < ‖f u‖}
  have hsub : sphere (0 : ℂ) (r/2) ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨z,t⟩ ⟨hz',ht⟩
    change t = 0 at ht
    subst t
    obtain ⟨⟨hg,_⟩,hne,_⟩ := hbox z (sphere_subset_closedBall hz') 0 (mem_ball_self hr)
    have hzn : z ≠ 0 := by
      intro he
      change dist z 0 = r/2 at hz'
      rw [he,dist_self] at hz'
      exact hr'.ne hz'
    have hc : ContinuousAt (fun u : ℂ × ℝ => f (0,u.2)) (z,0) :=
      hd.self_of_nhds.1.comp (f := fun u : ℂ × ℝ => (0,u.2)) (continuousAt_const.prodMk continuousAt_snd)
    apply mem_interior_iff_mem_nhds.mpr
    apply hc.norm.eventually_lt hg.norm
    change ‖f 0‖ < ‖f (z,0)‖
    rw [hz,norm_zero]
    exact norm_pos_iff.mpr (hne hzn)
  obtain ⟨_,V,_,hv,hs',h0,he⟩ := generalized_tube_lemma (isCompact_sphere _ _)
    isCompact_singleton isOpen_interior hsub
  filter_upwards [hv.mem_nhds (h0 (mem_singleton _)),ball_mem_nhds 0 hr] with t ht htr
  have hslice : DifferentiableOn ℂ (fun z => f (z,t)) D :=
    fun z hz' => (hbox z hz' t htr).1.2.differentiableWithinAt
  obtain ⟨z,hz',hgz⟩ := minimum_on_disc hr' hslice
    (fun z hzs => show (z,t) ∈ U from interior_subset (he (show (z,t) ∈ _ from ⟨hs' hzs,ht⟩)))
  exact ⟨z,(hbox z hz' t htr).2.2,hgz⟩

variable {K : Set P} {p : P} {U : Set P} {q : ℕ} {g : Vec → ℂ}
    (S : SmoothPatch K p)

/-- Either the entire central germ lies in the section, or the transverse
projection of the section covers a neighborhood of zero. -/
theorem section_dichotomy (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hp : p ∈ zeros g) (hu : U ∈ 𝓝 p) :
    (∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ zeros g) ∨
    (∀ᶠ t in 𝓝 (0 : ℝ), ∃ y ∈ (K ∩ zeros g) ∩ U,
      y ∈ S.e.target ∧ (S.e.symm y).2.1 = t) := by
  obtain ⟨T⟩ := S.tube
  let e := fun w : ℂ × ℝ => (w.1,w.2,(0 : ℝ))
  have he : Continuous e := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  let f := fun w : ℂ × ℝ => g (T.u w.2 w.1)
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ × ℝ),
      ContinuousAt f w ∧ DifferentiableAt ℂ (fun z => f (z,w.2)) w.1 := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds (0 : ℂ) T.hr),
      continuousAt_snd.preimage_mem_nhds (ball_mem_nhds (0 : ℝ) T.hr)] with w hz hs
    refine ⟨?_,(hg _).comp _ (T.hol hs hz).differentiableAt⟩
    have h' := (S.e.continuousAt (T.src _ hz _ hs)).comp (f := e) he.continuousAt
    have hc := ((chart T.j).continuousAt (T.aff _ hz _ hs)).comp (f := S.e ∘ e) h'
    exact hg.continuous.continuousAt.comp (f := rep T.j ∘ chart T.j ∘ S.e ∘ e)
      ((continuous_rep T.j).continuousAt.comp hc)
  have hh : AnalyticAt ℂ (fun z => f (z,0)) 0 := by
    have hh' : DifferentiableOn ℂ (fun z => f (z,0)) (ball 0 T.r) :=
      fun z hz => ((hg _).comp _ (T.hol (mem_ball_self T.hr) hz).differentiableAt).differentiableWithinAt
    exact hh'.analyticOnNhd isOpen_ball 0 (mem_ball_self T.hr)
  rcases hh.eventually_eq_zero_or_eventually_ne_zero with h0|hn
  · left
    filter_upwards [h0,ball_mem_nhds (0 : ℂ) T.hr] with z hz hw
    obtain ⟨hv,hi⟩ := T.image (mem_ball_self T.hr) hw
    exact ⟨_,hv,hi,hz⟩
  right
  let A := {w : ℂ × ℝ | w.1 ∈ ball 0 T.r ∧ w.2 ∈ ball 0 T.r ∧ S.e (e w) ∈ U}
  have hA : A ∈ 𝓝 0 := by
    have hU : U ∈ 𝓝 (S.e 0) := by rwa [S.center]
    have hmem : ∀ᶠ w in 𝓝 (0 : ℂ × ℝ), S.e (e w) ∈ U :=
      ((S.e.continuousAt S.src).comp (f := e) he.continuousAt).preimage_mem_nhds hU
    filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds (0 : ℂ) T.hr),
      continuousAt_snd.preimage_mem_nhds (ball_mem_nhds (0 : ℝ) T.hr),hmem] with w hz hs hu'
    exact ⟨hz,hs,hu'⟩
  have hz : f 0 = 0 := by
    obtain ⟨hv,hi⟩ := T.image (mem_ball_self T.hr) (mem_ball_self T.hr)
    exact (mem_zero_scalar hom hv).mp ((hi.trans S.center).symm ▸ hp)
  filter_upwards [zero_nearby hd hA hz hn] with t ht
  obtain ⟨z,⟨hw,hs,hu'⟩,hz'⟩ := ht
  obtain ⟨hv,hi⟩ := T.image hs hw
  have src := T.src z hw t hs
  refine ⟨S.e (z,t,0),⟨⟨(S.flat _ src).mpr rfl,_,hv,hi,hz'⟩,hu'⟩,S.e.map_source src,?_⟩
  rw [S.e.left_inv src]

/-- One of the three real coordinates on the hypersurface sends the
section in the prescribed neighborhood onto a set containing an interval. -/
theorem section_interval (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hp : p ∈ zeros g) (hu : U ∈ 𝓝 p) :
    let D := (K ∩ zeros g) ∩ (U ∩ S.e.target)
    ((fun y => (S.e.symm y).1.re) '' D ∈ 𝓝 (0 : ℝ)) ∨
    ((fun y => (S.e.symm y).2.1) '' D ∈ 𝓝 (0 : ℝ)) := by
  dsimp only
  rcases S.section_dichotomy hg hom hp hu with hs|ht
  · left
    have hU : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ U :=
      S.slice_cont.self_of_nhds.preimage_mem_nhds (by rwa [S.base])
    have hC : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.continuousAt (x := 0) |>.tendsto
    filter_upwards [hC.eventually hs,hC.eventually hU,hC.eventually S.in_source,
      hC.eventually S.in_set] with t ht hu' hsrc hK
    refine ⟨S.slice t,⟨⟨hK,ht⟩,hu',S.e.map_source hsrc⟩,?_⟩
    change (S.e.symm (S.e ((t : ℂ),0,0))).1.re = t
    rw [S.e.left_inv hsrc]
    rfl
  · right
    filter_upwards [ht] with t ht'
    obtain ⟨y,⟨hy,hy'⟩,he,ht''⟩ := ht'
    exact ⟨y,⟨hy,hy',he⟩,ht''⟩

end SmoothPatch

variable {K : Set P} {p : P} {U : Set P} {q : ℕ} {g : Vec → ℂ}

/-- Even a singular or nonreduced equation cannot cut out an isolated
point of a smooth Levi-flat. -/
theorem SmoothLeviFlat.perfect_section (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v) :
    Perfect (K ∩ zeros g) := by
  refine ⟨h.compact.isClosed.inter (zeros_closed hg.continuous hom), ?_⟩
  intro x hx
  obtain ⟨S⟩ := h.patches x hx.1
  have he : S.e.symm x = 0 := (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  apply accPt_iff_frequently.mpr
  intro hno
  let W := {y | ¬ (y ≠ x ∧ y ∈ K ∩ zeros g)}
  have hw : W ∈ 𝓝 x := hno
  let D := (K ∩ zeros g) ∩ (W ∩ S.e.target)
  have hbad (f : P → ℝ) (hf : f x = 0) (hm : f '' D ∈ 𝓝 (0 : ℝ)) : False := by
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
      filter_upwards [hm] with t ht
      obtain ⟨y,⟨hy,hy',_⟩,rfl⟩ := ht
      have hxy : y = x := by_contra fun hn => hy' ⟨hn,hy⟩
      rwa [hxy]
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
      (h0.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))).exists
    exact ht ht'
  rcases S.section_interval hg hom hx.2 hw with h1|h2
  · exact hbad (fun y => (S.e.symm y).1.re) (by simp [he]) h1
  · exact hbad (fun y => (S.e.symm y).2.1) (by simp [he]) h2

theorem SmoothLeviFlat.uncountable_section_at (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hp : p ∈ K ∩ zeros g) (hu : U ∈ 𝓝 p) :
    ¬ ((K ∩ zeros g) ∩ U).Countable := by
  obtain ⟨V,hv,hc,hs⟩ := exists_mem_nhds_isClosed_subset hu
  have hperf := h.perfect_section hg hom
  obtain ⟨hh,hn⟩ := hperf.closure_nhds_inter p hp
    (mem_interior_iff_mem_nhds.mpr hv) isOpen_interior
  intro ht
  apply perfect_uncountable hh hn
  apply ht.mono
  have he : closure (interior V ∩ (K ∩ zeros g)) ⊆ (K ∩ zeros g) ∩ V :=
    closure_minimal (fun _ h' => ⟨h'.2,interior_subset h'.1⟩) (hperf.closed.inter hc)
  exact fun _ hx => ⟨(he hx).1,hs (he hx).2⟩

theorem SmoothLeviFlat.uncountable_section (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    ¬ (K ∩ zeros g).Countable := by
  obtain ⟨v,hv,hp,hz⟩ := h.discs.meets h.nonempty h.compact g hg hom
  exact perfect_uncountable (h.perfect_section hg hom) ⟨_,hp,v,hv,rfl,hz⟩

theorem no_smooth_of_countable_section (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hc : (K ∩ zeros g).Countable) : ¬ SmoothLeviFlat K :=
  fun h => h.uncountable_section hg hom hc

end Levi.CP2
