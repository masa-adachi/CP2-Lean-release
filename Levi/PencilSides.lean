import Levi.PencilOmission

/-!
# Bounded fiber charts from separation and transversality

Assume the complement has two open sides, both incident to every point
of the real hypersurface. A transverse fiber meets each side near every
intersection point. This follows by straightening in a way that preserves
the pencil parameter, then moving horizontally at constant transverse
coordinate. Sending one point of the opposite side to infinity gives a
bounded planar chart on the entire side, with its true frontier.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

structure PencilSides (M : Set P) where
  side : Bool → Set P
  opened : ∀ i, IsOpen (side i)
  disjoint : Disjoint (side false) (side true)
  cover : side false ∪ side true = Mᶜ
  boundary : ∀ i, frontier (side i) = M

variable {M : Set P} {t w : ℂ}

namespace PencilSides

variable (h : PencilSides M)

theorem disjoint_other (i : Bool) : Disjoint (h.side i) (h.side (!i)) := by
  cases i
  · exact h.disjoint
  · exact h.disjoint.symm

theorem cover_other (i : Bool) : h.side i ∪ h.side (!i) = Mᶜ := by
  cases i
  · exact h.cover
  · exact (union_comm _ _).trans h.cover

private theorem affine_nhds (p : ℂ × ℂ) :
    Filter.map affinePoint (𝓝 p) = 𝓝 (affinePoint p) := by
  let e := Homeomorph.prodComm ℂ ℂ
  have he : affinePoint = (chart 1).symm ∘ e := by
    funext q
    have hr : rep 1 (e q) = ![q.1,1,q.2] := by
      funext i
      fin_cases i <;> simp [rep,e]
    change point ![q.1,1,q.2] = Levi.CP2.mk (rep 1 (e q)) (rep_ne 1 (e q))
    rw [← hr,point_eq (rep_ne 1 (e q))]
  rw [he,← Filter.map_map,e.map_nhds_eq,(chart 1).symm.map_nhds_eq (by trivial)]
  rfl

private theorem straighten {p : ℂ × ℂ} {H : ℂ × ℂ → ℂ}
    (ha : AnalyticAt ℂ H p) (hd : fderiv ℂ H p (0,1) ≠ 0) :
    ∃ E : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      p ∈ E.source ∧ ∀ q, E q = (q.1,H q) := by
  let f (q : ℂ × ℂ) := (q.1,H q)
  have hf : AnalyticAt ℂ f p := analyticAt_fst.prod ha
  have he : fderiv ℂ f p = (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ H p) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt).fderiv
  have hi : Function.Injective (fderiv ℂ f p).toLinearMap := by
    suffices ∀ x, fderiv ℂ f p x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (this (x-y) (by rw [map_sub]; exact sub_eq_zero.mpr hxy))
    intro x hx
    rw [he] at hx
    have hx₁ : x.1 = 0 := congrArg Prod.fst hx
    have hx₂ : fderiv ℂ H p x = 0 := congrArg Prod.snd hx
    have hxs : x = x.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp [hx₁]
    rw [hxs,map_smul,smul_eq_mul] at hx₂
    exact Prod.ext hx₁ ((mul_eq_zero.mp hx₂).resolve_right hd)
  let A := (LinearEquiv.ofBijective (fderiv ℂ f p).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := hf.hasStrictFDerivAt
  exact ⟨hs.toPartialHomeomorph f,hs.mem_toPartialHomeomorph_source,fun _ => rfl⟩

/-- At a transverse intersection, each side accumulates on the same
fiber. We do not impose a sign convention on local defining functions. -/
theorem accumulates (i : Bool) (hm : affinePoint (t,w) ∈ M)
    {H : ℂ × ℂ → ℂ} (ha : AnalyticAt ℂ H (t,w))
    (hd : fderiv ℂ H (t,w) (0,1) ≠ 0)
    (he : ∀ᶠ q in 𝓝 (t,w), affinePoint q ∈ M ↔ (H q).im = 0) :
    w ∈ closure {z | affinePoint (t,z) ∈ h.side i} := by
  obtain ⟨E,hs,hE⟩ := straighten ha hd
  refine mem_closure_iff_nhds.mpr ?_
  intro U hU
  let p := (t,w)
  change p ∈ E.source at hs
  have ht : E p ∈ E.target := E.map_source hs
  have hn : Tendsto E.symm (𝓝 (E p)) (𝓝 p) := by
    simpa only [E.left_inv hs] using (E.continuousAt_symm ht).tendsto
  have hh : ∀ᶠ q in 𝓝 (E p), q ∈ E.target ∧ (E.symm q).2 ∈ U ∧
      (affinePoint (E.symm q) ∈ M ↔ q.2.im = 0) := by
    filter_upwards [E.open_target.eventually_mem ht,hn.eventually he,
      (continuous_snd.continuousAt.tendsto.comp hn).eventually (eventually_mem_set.mpr hU)]
      with q hq hq' hq''
    have hh : H (E.symm q) = q.2 :=
      congrArg Prod.snd ((hE _).symm.trans (E.right_inv hq))
    exact ⟨hq,hq'',by rwa [hh] at hq'⟩
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff_ball.mp hh
  have hem : affinePoint p ∈ closure (h.side i) :=
    frontier_subset_closure (by rw [h.boundary]; exact hm)
  have hmap : Filter.map (affinePoint ∘ E.symm) (𝓝 (E p)) = 𝓝 (affinePoint p) := by
    rw [← Filter.map_map,E.symm.map_nhds_eq ht,E.left_inv hs,affine_nhds]
  have hball : (affinePoint ∘ E.symm) '' ball (E p) r ∈ 𝓝 (affinePoint p) :=
    hmap ▸ image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := mem_closure_iff_nhds.mp hem _ hball
  have hq₀ : q.2.im ≠ 0 := by
    intro hq₀
    have hnot : affinePoint (E.symm q) ∈ Mᶜ := by rw [← h.cover_other i]; exact Or.inl hq'
    exact hnot ((hsub _ hq).2.2.mpr hq₀)
  rw [mem_ball,Prod.dist_eq,hE] at hq
  have hq₁ : q.1 ∈ ball t r := (max_lt_iff.mp hq).1
  have hline (z : ℂ) (hz : z ∈ ball t r) : (z,q.2) ∈ ball (E p) r := by
    rw [mem_ball,Prod.dist_eq,hE]
    exact max_lt_iff.mpr ⟨hz,(max_lt_iff.mp hq).2⟩
  let f (z : ℂ) := affinePoint (E.symm (z,q.2))
  have hc : IsPreconnected (f '' ball t r) := by
    refine (convex_ball t r).isPreconnected.image f ?_
    intro z hz
    exact (affinePoint_continuous.continuousAt.comp ((E.continuousAt_symm
      (hsub _ (hline _ hz)).1).comp (f := fun z => (z,q.2))
        (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  have hc' : f '' ball t r ⊆ h.side i ∪ h.side (!i) := by
    rw [h.cover_other i]
    rintro _ ⟨z,hz,rfl⟩ hm'
    exact hq₀ ((hsub _ (hline _ hz)).2.2.mp hm')
  have hgood := hc.subset_left_of_subset_union (h.opened i) (h.opened (!i)) (h.disjoint_other i)
    hc' ⟨f q.1,mem_image_of_mem _ hq₁,hq'⟩
  have hfin := hsub _ (hline _ (mem_ball_self hr))
  refine ⟨(E.symm (t,q.2)).2,hfin.2.1,?_⟩
  have hs' : (E.symm (t,q.2)).1 = t :=
    congrArg Prod.fst ((hE _).symm.trans (E.right_inv hfin.1))
  change affinePoint (t,(E.symm (t,q.2)).2) ∈ h.side i
  rw [← show E.symm (t,q.2) = (t,(E.symm (t,q.2)).2) from Prod.ext hs' rfl]
  exact hgood (mem_image_of_mem _ (mem_ball_self hr))

private theorem omitted_cont (t a : ℂ) : Continuous (omittedPoint t a) := by
  have hn (s : ℂ) : omittedLift t a s ≠ 0 := by
    by_cases hs : s = 0
    · exact nonzero_of_coord (i := 2) (by simp [omittedLift,hs])
    · exact nonzero_of_coord (i := 1) (by simp [omittedLift,hs])
  have hc : Continuous (omittedLift t a) := (continuous_id.smul continuous_const).add continuous_const
  exact continuous_iff_continuousAt.mpr fun s => (continuousAt_point (hn s)).comp hc.continuousAt

private theorem omitted_inv {s : ℂ} (t a : ℂ) (hs : s ≠ 0) :
    omittedPoint t a s = affinePoint (t,s⁻¹+a) := by
  have hw : s⁻¹ + a ≠ a := by simpa using inv_ne_zero hs
  simpa using omittedPoint_eq t hw

/-- For one side choose the removed point in the other. -/
theorem bounded (i : Bool) {a : ℂ} (ha : affinePoint (t,a) ∈ h.side (!i)) :
    Bornology.IsBounded (omittedPoint t a ⁻¹' h.side i) := by
  have hi : Tendsto (fun s : ℂ => s⁻¹+a) (Bornology.cobounded ℂ) (𝓝 a) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).add_const a
  have hp := (affinePoint_continuous.tendsto (t,a)).comp
    ((tendsto_const_nhds (x := t)).prodMk_nhds hi)
  apply Bornology.isBounded_def.mpr
  filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ),
    hp.eventually ((h.opened _).eventually_mem ha)] with s hs hother
  change omittedPoint t a s ∉ h.side i
  rw [omitted_inv t a hs]
  exact fun hthis => Set.disjoint_left.mp (h.disjoint_other i) hthis hother

variable (hc : point ![0,0,1] ∉ M)
  (ht : ∀ w, affinePoint (t,w) ∈ M → ∃ H : ℂ × ℂ → ℂ,
    AnalyticAt ℂ H (t,w) ∧ fderiv ℂ H (t,w) (0,1) ≠ 0 ∧
    ∀ᶠ q in 𝓝 (t,w), affinePoint q ∈ M ↔ (H q).im = 0)

include hc ht in
theorem frontier_eq (i : Bool) (a : ℂ) :
    frontier (omittedPoint t a ⁻¹' h.side i) = omittedPoint t a ⁻¹' M := by
  have ho := (h.opened i).preimage (omitted_cont t a)
  rw [ho.frontier_eq]
  ext s
  constructor
  · intro hs
    rw [mem_preimage,← h.boundary i,(h.opened i).frontier_eq]
    refine ⟨?_,hs.2⟩
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨r,hr,hr'⟩ := mem_closure_iff_nhds.mp hs.1 _
      ((omitted_cont t a).continuousAt.preimage_mem_nhds hU)
    exact ⟨omittedPoint t a r,hr,hr'⟩
  intro hm
  change omittedPoint t a s ∈ M at hm
  refine ⟨?_,?_⟩
  · have hs : s ≠ 0 := fun he => hc (by simpa [omittedPoint,omittedLift,he] using hm)
    rw [omitted_inv t a hs] at hm
    obtain ⟨H,ha,hd,he⟩ := ht _ hm
    have hnear := h.accumulates i hm ha hd he
    let f (z : ℂ) := (z-a)⁻¹
    have hn : s⁻¹ + a ≠ a := by simpa using inv_ne_zero hs
    have hf : ContinuousAt f (s⁻¹+a) :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)
    refine mem_closure_iff_nhds.mpr ?_
    intro U hU
    have h' : U ∈ 𝓝 (f (s⁻¹+a)) := by simpa [f] using hU
    obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff_nhds.mp hnear _ (inter_mem
      (hf.preimage_mem_nhds h') (continuousAt_id.eventually_ne hn))
    change z ≠ a at hz'
    exact ⟨f z,hz,by rw [mem_preimage,show f z = (z-a)⁻¹ from rfl,omittedPoint_eq t hz']; exact hz''⟩
  · rw [← h.boundary i,(h.opened i).frontier_eq] at hm
    exact hm.2

include h hc in
theorem charts (hm : ∃ w, affinePoint (t,w) ∈ M)
    (ht' : ∀ w, affinePoint (t,w) ∈ M → ∃ H : ℂ × ℂ → ℂ,
      AnalyticAt ℂ H (t,w) ∧ fderiv ℂ H (t,w) (0,1) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (t,w), affinePoint q ∈ M ↔ (H q).im = 0) :
    Nonempty (OmittedCharts M t) := by
  obtain ⟨w,hw⟩ := hm
  obtain ⟨H,ha,hd,he⟩ := ht' _ hw
  have hex (i : Bool) : ∃ z, affinePoint (t,z) ∈ h.side (!i) := by
    obtain ⟨z,_,hz⟩ := mem_closure_iff_nhds.mp (h.accumulates (!i) hw ha hd he) _ univ_mem
    exact ⟨z,hz⟩
  choose a hA using hex
  let D (i : Bool) := omittedPoint t (a i) ⁻¹' h.side i
  refine ⟨⟨a,D,fun i => (h.opened i).preimage (omitted_cont _ _),fun i => h.bounded i (hA i),
    fun i => h.frontier_eq hc ht' i (a i),?_,?_,?_⟩⟩
  · have hm : point ![0,0,1] ∈ h.side false ∪ h.side true := by rw [h.cover]; exact hc
    have he (i : Bool) : (0:ℂ) ∈ D i ↔ point ![0,0,1] ∈ h.side i := by
      simp [D,omittedPoint,omittedLift]
    rcases hm with h₁|h₂
    · refine ⟨false,(he false).mpr h₁,?_⟩
      rintro (_|_) hj
      · rfl
      · exact False.elim (Set.disjoint_left.mp h.disjoint h₁ ((he true).mp hj))
    · refine ⟨true,(he true).mpr h₂,?_⟩
      rintro (_|_) hj
      · exact False.elim (Set.disjoint_left.mp h.disjoint ((he false).mp hj) h₂)
      · rfl
  · intro z hz
    have hm : affinePoint (t,z) ∈ h.side false ∪ h.side true := by rw [h.cover]; exact hz
    have hex' : ∃ i, affinePoint (t,z) ∈ h.side i := hm.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨i,hi⟩ := hex'
    have hn : z ≠ a i := fun he => Set.disjoint_left.mp (h.disjoint_other i) hi (he.symm ▸ hA i)
    exact ⟨i,hn,by unfold D; rw [mem_preimage,omittedPoint_eq t hn]; exact hi⟩
  · intro z i j hi hzi hj hzj
    unfold D at hzi hzj
    rw [mem_preimage,omittedPoint_eq t hi] at hzi
    rw [mem_preimage,omittedPoint_eq t hj] at hzj
    cases i <;> cases j
    · rfl
    · exact False.elim (Set.disjoint_left.mp h.disjoint hzi hzj)
    · exact False.elim (Set.disjoint_left.mp h.disjoint hzj hzi)
    · rfl

end PencilSides

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}
  {ι : Type*} {B : Levi.FlowBox.Boxes P ι}

/-- Every pencil member meets the proposed hypersurface. The point at
infinity is the center, already known to lie outside it. -/
theorem GenericCenter.affine_meets (hc : GenericCenter F K v w u) (h : Presents F B)
    (hK : B.atlas.RegularCompact K) (t : ℂ) :
    ∃ z, affinePoint (t,z) ∈ recenter K v w u := by
  let x := t • w + u
  obtain ⟨L,hL,hx,hv⟩ := equation_through_pair x v
  have hf : LineFrame L x v := by
    refine ⟨hL,hx,hv,linearIndependent_fin2.mpr ⟨hc.nonzero,?_⟩⟩
    intro b he
    change b • v = x at he
    have he' : centeredMap v w u ![0,0,b] = centeredMap v w u ![t,1,0] := by
      simp [centeredMap_apply,he,x]
    exact zero_ne_one (α := ℂ) (congrFun (hc.normalized.invertible.1 he') 1)
  obtain ⟨y,hy,hk,hl⟩ := (h.discs hK).meets_line hK.nonempty hK.compact L
  rw [← point_eq hy] at hk
  obtain ⟨a,b,he⟩ := hf.span hl
  have ha : a ≠ 0 := by
    intro he'
    rw [he',zero_smul,zero_add] at he
    have hb : b ≠ 0 := fun h₀ => hy (by rw [← he,h₀,zero_smul])
    exact hc.outside (by rwa [← he,point_smul hc.nonzero hb] at hk)
  refine ⟨b/a,(hc.normalized.mem_recenter (nonzero_of_coord (i := 1) one_ne_zero)).mpr ?_⟩
  have h₀ : y = a • centeredMap v w u ![t,1,b/a] := by
    rw [← he]
    simp [centeredMap_apply,x,smul_add,smul_smul,mul_div_cancel₀ _ ha]
  rw [h₀,point_smul (fun h₁ => hy (by rw [h₀,h₁,smul_zero])) ha] at hk
  exact hk

private theorem projective_inverse (A : Vec ≃L[ℂ] Vec) :
    Function.LeftInverse (projectiveAction (A.symm : Vec →L[ℂ] Vec))
      (projectiveAction (A : Vec →L[ℂ] Vec)) := by
  intro p
  let x := ConeMetric.liftP p
  have hx : x ≠ 0 := ConeMetric.liftP_ne p
  have hp : point x = p := ConeMetric.point_liftP p
  have hn : A x ≠ 0 := fun he => hx (A.injective (he.trans (map_zero _).symm))
  rw [← hp,projectiveAction_point (L := A.toContinuousLinearMap) A.injective hx,
    projectiveAction_point (L := A.symm.toContinuousLinearMap)
      (x := A.toContinuousLinearMap x) A.symm.injective hn]
  exact congrArg point (A.symm_apply_apply x)

/-- Pull the two sides back by the change of homogeneous coordinates. -/
def PencilSides.recenter (h : PencilSides M) (hc : NormalizedCenter F v w u) :
    PencilSides (recenter M v w u) := by
  let A := (LinearEquiv.ofBijective (centeredMap v w u).toLinearMap
    hc.invertible).toContinuousLinearEquiv
  let g : P ≃ₜ P :=
    { toFun := projectiveAction (centeredMap v w u)
      invFun := projectiveAction (A.symm : Vec →L[ℂ] Vec)
      left_inv := projective_inverse A
      right_inv := projective_inverse A.symm
      continuous_toFun := continuous_projectiveAction hc.invertible.1
      continuous_invFun := continuous_projectiveAction A.symm.injective }
  refine ⟨fun i => g ⁻¹' h.side i,fun i => (h.opened i).preimage g.continuous,
    h.disjoint.preimage g,?_,?_⟩
  · rw [← preimage_union,h.cover]
    rfl
  · intro i
    rw [← g.preimage_frontier,h.boundary]
    rfl

end Levi.ConePencil
