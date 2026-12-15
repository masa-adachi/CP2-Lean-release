import Levi.AlgebraicObstruction

/-!
# Perfect hyperplane and hypersurface sections

An isolated point of a hypersurface section of a regular compact
saturated set must lie on a transversely isolated plaque. Indeed, on a
small circle in the central plaque the modulus of the local equation is
strictly larger than at the center. This persists on nearby plaques, so
each must have a zero by the maximum modulus principle for reciprocals.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.FlowBox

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

/-- If g vanishes at the center but nowhere else nearby on that slice,
every nearby slice has a zero in the prescribed neighborhood. -/
theorem zeros_persist {g : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {A : Set (ℂ × ℂ)}
    (hd : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ g w)
    (ha : A ∈ 𝓝 p) (hz : g p = 0)
    (hi : ∀ w ∈ A, w.2 = p.2 → g w = 0 → w = p) :
    ∀ᶠ t in 𝓝 p.2, ∃ z : ℂ, (z,t) ∈ A ∧ g (z,t) = 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hd.and (eventually_mem_set.mpr ha))
  let D := closedBall p.1 (r/2)
  have hr' := half_pos hr
  have hbox (z : ℂ) (hz' : z ∈ D) (t : ℂ) (ht : t ∈ ball p.2 r) :
      DifferentiableAt ℂ g (z,t) ∧ (z,t) ∈ A := by
    apply hball
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨closedBall_subset_ball (half_lt_self hr) hz', ht⟩
  let U := {u : ℂ × ℂ | ‖g (p.1,u.2)‖ < ‖g u‖}
  have hsub : sphere p.1 (r/2) ×ˢ ({p.2} : Set ℂ) ⊆ interior U := by
    rintro ⟨z,t⟩ ⟨hz',ht⟩
    change t = p.2 at ht
    subst t
    obtain ⟨hg,hA⟩ := hbox z (sphere_subset_closedBall hz') p.2 (mem_ball_self hr)
    have hne : g (z,p.2) ≠ 0 := by
      intro he
      have eq : z = p.1 := congrArg Prod.fst (hi _ hA rfl he)
      change dist z p.1 = r/2 at hz'
      rw [eq, dist_self] at hz'
      exact hr'.ne hz'
    have hc : ContinuousAt (fun u : ℂ × ℂ => g (p.1,u.2)) (z,p.2) :=
      hd.self_of_nhds.continuousAt.comp (continuousAt_const.prodMk continuousAt_snd)
    apply mem_interior_iff_mem_nhds.mpr
    apply hc.norm.eventually_lt hg.continuousAt.norm
    change ‖g p‖ < ‖g (z,p.2)‖
    rw [hz,norm_zero]
    exact norm_pos_iff.mpr hne
  obtain ⟨_,V,_,hv,hs,h0,he⟩ := generalized_tube_lemma (isCompact_sphere _ _)
    isCompact_singleton isOpen_interior hsub
  filter_upwards [hv.mem_nhds (h0 (mem_singleton _)),ball_mem_nhds p.2 hr] with t ht htr
  have hslice : DifferentiableOn ℂ (fun z => g (z,t)) D := fun z hz' =>
    ((hbox z hz' t htr).1.comp z (differentiableAt_id.prodMk
      (differentiableAt_const _))).differentiableWithinAt
  obtain ⟨z,hz',hgz⟩ := minimum_on_disc hr' hslice
    (fun z hzs => show (z,t) ∈ U from interior_subset (he (show (z,t) ∈ _ from ⟨hs hzs,ht⟩)))
  exact ⟨z,(hbox z hz' t htr).2,hgz⟩

variable {I : Type*} {B : Boxes P I} {K : Set P} {q : ℕ} {g : Vec → ℂ}

/-- An isolated zero forces an isolated transverse coordinate. -/
theorem LiftedBoxes.single_of_isolated_zero (h : LiftedBoxes B) (hK : B.atlas.RegularCompact K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    {x : P} (hx : x ∈ K ∩ zeros g)
    (hiso : ∀ᶠ y in 𝓝 x, y ≠ x → y ∉ K ∩ zeros g) : B.atlas.SinglePlaque K x := by
  obtain ⟨i,hi⟩ := hK.regular hx.1
  let p := B.e i x
  obtain ⟨v,ha,he⟩ := h i x hi
  have ht : p ∈ (B.e i).target := (B.e i).map_source hi
  have hl : (B.e i).symm p = x := (B.e i).left_inv hi
  have hloc : ∀ᶠ w in 𝓝 p, (B.e i).symm w ≠ x → (B.e i).symm w ∉ K ∩ zeros g := by
    have htend := ((B.e i).continuousAt_symm ht).tendsto
    rw [hl] at htend
    exact htend.eventually hiso
  let A := {w | w ∈ (B.e i).target ∧
    (∃ hv : v w ≠ 0, mk (v w) hv = (B.e i).symm w) ∧
    ((B.e i).symm w ≠ x → (B.e i).symm w ∉ K ∩ zeros g)}
  have hA : A ∈ 𝓝 p := ((B.e i).open_target.eventually_mem ht).and (he.and hloc)
  have hd : ∀ᶠ w in 𝓝 p, DifferentiableAt ℂ (g ∘ v) w :=
    ha.eventually_analyticAt.mono fun w hw => (hg _).comp _ hw.differentiableAt
  have hz : (g ∘ v) p = 0 := by
    obtain ⟨hn,hn'⟩ := he.self_of_nhds
    apply (mem_zero_scalar hom hn).mp
    exact (hn'.trans hl).symm ▸ hx.2
  have force (w : ℂ × ℂ) (hw : w ∈ A) (htw : w.2 ∈ B.atlas.trace K i)
      (hwz : (g ∘ v) w = 0) : w = p := by
    obtain ⟨hwt,⟨hn,hn'⟩,hno⟩ := hw
    obtain ⟨y,⟨hy,hyK⟩,heq⟩ := htw
    have hy' : (B.e i).symm w ∈ K := by
      apply hK.saturated hyK
      refine B.atlas.step_leaf ⟨i,hy,(B.e i).map_target hwt,?_⟩
      change B.t i y = (B.e i ((B.e i).symm w)).2
      rw [(B.e i).right_inv hwt]
      exact heq
    have hgz : (B.e i).symm w ∈ zeros g := ⟨v w,hn,hn',hwz⟩
    have he' : (B.e i).symm w = x := by_contra fun h' => hno h' ⟨hy',hgz⟩
    exact ((B.e i).right_inv hwt).symm.trans (congrArg (B.e i) he')
  have keep := zeros_persist hd hA hz (fun w hw e =>
    force w hw ⟨x,⟨hi,hx.1⟩,e.symm⟩)
  obtain ⟨V,hv,ho,hp⟩ := _root_.eventually_nhds_iff.mp keep
  refine ⟨i,hi,V,ho,hp,?_⟩
  intro t ht' htr
  obtain ⟨z,hw,hwz⟩ := hv t ht'
  exact congrArg Prod.snd (force (z,t) hw htr hwz)

/-- Every point in the intersection is an accumulation point. -/
theorem LiftedBoxes.perfect_section (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    (hn : B.atlas.NoCompactLeaf)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v) :
    Perfect (K ∩ zeros g) := by
  refine ⟨hK.compact.isClosed.inter (zeros_closed hg.continuous hom), ?_⟩
  intro p hp
  apply accPt_iff_frequently.mpr
  intro hiso
  apply hn p
  apply B.atlas.compactLeaf_of_single_plaque hK hp.1
  apply h.single_of_isolated_zero hK.toRegularCompact hg hom hp
  filter_upwards [hiso] with y hy hne hmem
  exact hy ⟨hne,hmem⟩

/-- The intersection is infinite for hypersurfaces of positive degree. -/
theorem LiftedBoxes.infinite_section (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    (hn : B.atlas.NoCompactLeaf)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    (K ∩ zeros g).Infinite := by
  obtain ⟨v,hv,hp,hz⟩ := (h.discs hK.regular hK.saturated).meets
    hK.nonempty hK.compact g hg hom
  let p := mk v hv
  have hpm : p ∈ K ∩ zeros g := ⟨hp,v,hv,rfl,hz⟩
  intro hfin
  have hfreq := accPt_iff_frequently.mp ((h.perfect_section hK hn hg hom).acc p hpm)
  have hcl := (hfin.diff (t := {p})).isClosed
  have he : ((K ∩ zeros g) \ {p})ᶜ ∈ 𝓝 p :=
    hcl.isOpen_compl.mem_nhds (fun h' => h'.2 rfl)
  obtain ⟨_,⟨hne,hmem⟩,hout⟩ := (hfreq.and_eventually (eventually_mem_set.mpr he)).exists
  exact hout ⟨hmem,hne⟩


/-- In a projective presentation no separate no-compact-leaf hypothesis
is needed. Every positive-degree hypersurface meets the minimal set in
a nonempty perfect set, even if the hypersurface is singular. -/
theorem Presents.perfect_section {d : ℕ} {F : Form d}
    (h : Presents F B) (hK : B.atlas.Exceptional K) (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    Perfect (K ∩ zeros g) ∧ (K ∩ zeros g).Infinite :=
  ⟨h.hol.perfect_section hK h.no_compact_leaf hg hom,
    h.hol.infinite_section hK h.no_compact_leaf hg hom⟩

open MvPolynomial
variable {d : ℕ} {F : Form d} {G : MvPolynomial (Fin 3) ℂ}

/-- For an irreducible curve, all but finitely many points of the
intersection are transverse, in the sense that one of the minors of the
defining and normal covectors is nonzero. -/
theorem Presents.finite_tangencies (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hir : Irreducible G)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G) :
    ∃ i j : Fin 3, (zeros (fun v => eval v G) ∩ zeros (fun v =>
      F.A v i * grad (fun u => eval u G) v j -
      F.A v j * grad (fun u => eval u G) v i)).Finite := by
  let g := fun v : Vec => eval v G
  have ha : ∀ v, AnalyticAt ℂ g v := Levi.EntirePolynomial.eval_analyticAt G
  have hn : ∃ v, g v ≠ 0 := by
    by_contra! he
    exact hir.ne_zero (MvPolynomial.funext (fun v => (he v).trans (map_zero (eval v)).symm))
  by_contra hno
  apply h.curve_contradiction _ hK.toRegularCompact
  apply h.curve_of_darboux (g := g) (fun v => (ha v).differentiableAt) hom hn
  intro i j
  let Y := fun v : Vec => F.A v i * grad g v j - F.A v j * grad g v i
  have hd : Differentiable ℂ Y :=
    ((F.entire i).mul (differentiable_pi.mp (grad_diff ha) j)).sub
      ((F.entire j).mul (differentiable_pi.mp (grad_diff ha) i))
  have hy (c : ℂ) (v : Vec) : Y (c • v) = c ^ (d+1+q) * Y v := by
    simp only [Y,F.hom,grad_hom ha hom,Pi.smul_apply,smul_eq_mul,pow_add]
    ring
  obtain ⟨H,hH⟩ := Levi.EntirePolynomial.exists_eval Y hd hy
  have hdvd : G ∣ H := by
    apply hir.dvd_or_isRelPrime.resolve_right
    intro cop
    apply hno
    refine ⟨i,j,finite_common_zeros (K := zeros g ∩ zeros Y) cop ?_ ?_⟩
    · rintro v ⟨hv,hg,_⟩
      exact (mem_zero_scalar hom hv).mp hg
    · rintro v ⟨hv,_,hy'⟩
      exact (hH v).trans ((mem_zero_scalar hy hv).mp hy')
  obtain ⟨J,hJ⟩ := hdvd
  refine ⟨fun v => eval v J, Levi.EntirePolynomial.eval_analyticAt J, ?_⟩
  intro v
  change Y v = _
  rw [← hH,hJ,map_mul,mul_comm]

/-- Infinitely many transverse intersections with each irreducible curve. -/
theorem Presents.infinite_transverse (h : Presents F B) (hK : B.atlas.Exceptional K)
    (hir : Irreducible G)
    (hom : ∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G) :
    ∃ i j : Fin 3, ((K ∩ zeros (fun v => eval v G)) \ zeros (fun v =>
      F.A v i * grad (fun u => eval u G) v j -
      F.A v j * grad (fun u => eval u G) v i)).Infinite := by
  obtain ⟨i,j,hf⟩ := h.finite_tangencies hK hir hom
  have hd : Differentiable ℂ (fun v => eval v G) :=
    fun v => (Levi.EntirePolynomial.eval_analyticAt G v).differentiableAt
  have hi := (h.perfect_section hK hd hom).2
  refine ⟨i,j,?_⟩
  intro he
  apply hi
  apply (hf.union he).subset
  intro p hp
  by_cases hz : p ∈ zeros (fun v => F.A v i * grad (fun u => eval u G) v j -
      F.A v j * grad (fun u => eval u G) v i)
  · exact Or.inl ⟨hp.2,hz⟩
  · exact Or.inr ⟨hp,hz⟩

end Levi.CP2
