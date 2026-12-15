import Levi.Smooth

/-!
# Holomorphic discs in a smooth Levi-flat and their common zero loci

A smooth foliated chart sends the horizontal complex line exactly onto
the complex tangent space. Any holomorphic disc in the hypersurface has
zero transverse derivative, hence stays in one slice locally. This makes
vanishing identically along discs a closed condition under limits of
their centers, by analytic continuation in fixed-size plaque discs.
-/

noncomputable section
namespace Levi.CP2

open Set Filter Topology Metric
open scoped ContDiff

variable {K : Set P} {p q : P} {v : ℂ → Vec} {f : Vec → ℂ} {n : ℕ}

/-- The points through which every holomorphic disc in K is locally
contained in the zero locus of f. -/
def SmoothCore (K : Set P) (f : Vec → ℂ) : Set P :=
  {p | p ∈ K ∧ ∀ v : ℂ → Vec, ∀ h : v 0 ≠ 0, mk (v 0) h = p → AnalyticAt ℂ v 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) → ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0}

namespace SmoothPatch

private abbrev E := ℂ × ℝ × ℝ
private abbrev W := ℂ × ℂ

/-- A real linear form on ℂ whose kernel is invariant under i vanishes. -/
private theorem transverse_zero (T : ℂ →L[ℝ] ℝ)
    (h : ∀ b, T b = 0 → T (Complex.I * b) = 0) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  let b := (T z) • (Complex.I * z) - T (Complex.I * z) • z
  have hb : T b = 0 := by simp only [b,map_sub,map_smul,smul_eq_mul]; ring
  have h' := h b hb
  have he : Complex.I * b = (T z) • (-z) - (T (Complex.I * z)) • (Complex.I * z) := by
    unfold b
    rw [mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [he,map_sub,map_smul,map_smul,map_neg,smul_eq_mul,smul_eq_mul] at h'
  change T z = 0
  nlinarith [sq_nonneg (T (Complex.I * z))]

private theorem tangent_linear (D : E →L[ℝ] W) (A : ℂ →L[ℝ] E)
    (C R : ℂ →L[ℂ] W) (inj : Function.Injective D)
    (hor : ∀ t, D (t,0,0) = C t) (disc : ∀ t, D (A t) = R t)
    (normal : ∀ t, (A t).2.2 = 0) : ∀ t, (A t).2.1 = 0 := by
  let T := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ)).comp A)
  have eq : T = 0 := by
    apply transverse_zero
    intro b hb
    have he : A b = ((A b).1,0,0) := Prod.ext rfl (Prod.ext hb (normal b))
    have hC : R b = C (A b).1 := (disc b).symm.trans ((congrArg D he).trans (hor _))
    have he' : A (Complex.I * b) = (Complex.I * (A b).1,0,0) := by
      apply inj
      rw [disc,hor,← smul_eq_mul,← smul_eq_mul,map_smul,map_smul,hC]
    change (A _).2.1 = 0
    rw [he']
  intro t
  exact DFunLike.congr_fun eq t

/-- Compute the two derivatives of a disc in local real coordinates.
The derivative of the embedding is injective because of its smooth inverse. -/
private theorem tangent_derivative (H : E → W) (G : W → E) (u : ℂ → E) (z : ℂ)
    (hH : DifferentiableAt ℝ H (u z)) (hG : DifferentiableAt ℝ G (H (u z)))
    (hinv : ∀ᶠ y in 𝓝 (u z), G (H y) = y)
    (hu : DifferentiableAt ℂ (H ∘ u) z)
    (hor : DifferentiableAt ℂ (fun w => H (w,(u z).2)) (u z).1)
    (hn : ∀ᶠ w in 𝓝 z, (u w).2.2 = 0)
    (hc : ContinuousAt u z) :
    HasFDerivAt (fun w => (u w).2.1) (0 : ℂ →L[ℝ] ℝ) z := by
  have h := hH.hasFDerivAt
  have g := hG.hasFDerivAt
  have he := (g.comp (u z) h).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (u z)).congr_of_eventuallyEq hinv)
  have inj : Function.Injective (fderiv ℝ H (u z)) := by
    intro a b hab
    have hi (x : E) : fderiv ℝ G (H (u z)) (fderiv ℝ H (u z) x) = x :=
      DFunLike.congr_fun he x
    exact (hi a).symm.trans ((congrArg (fderiv ℝ G (H (u z))) hab).trans (hi b))
  have du := (g.comp z (hu.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
    (show u =ᶠ[𝓝 z] G ∘ (H ∘ u) from
      (hc.tendsto.eventually hinv).mono fun _ e => e.symm)
  have dh := (h.comp z du).unique (hu.hasFDerivAt.restrictScalars ℝ)
  have hw := (hasFDerivAt_id (𝕜 := ℝ) (u z).1).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (u z).2 (u z).1)
  have hd := (h.comp (u z).1 (f := fun w => (w,(u z).2)) hw).unique
    (hor.hasFDerivAt.restrictScalars ℝ)
  have hz := du.snd.snd.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hn)
  have ht := tangent_linear (fderiv ℝ H (u z))
    ((fderiv ℝ G (H (u z))).comp ((fderiv ℂ (H ∘ u) z).restrictScalars ℝ))
    (fderiv ℂ (fun w => H (w,(u z).2)) (u z).1) (fderiv ℂ (H ∘ u) z)
    inj (fun t => DFunLike.congr_fun hd t) (fun t => DFunLike.congr_fun dh t)
    (fun t => DFunLike.congr_fun hz t)
  have eq : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ)).comp
        ((fderiv ℝ G (H (u z))).comp ((fderiv ℂ (H ∘ u) z).restrictScalars ℝ))) = 0 :=
    ContinuousLinearMap.ext ht
  have hs := du.snd.fst
  rw [eq] at hs
  exact hs

theorem analytic_projective {z : ℂ} (ha : AnalyticAt ℂ v z) (hv : v z ≠ 0)
    {j : Fin 3} (hj : point (v z) ∈ (chart j).source) :
    AnalyticAt ℂ (fun w => chart j (point (v w))) z := by
  have hn : v z j ≠ 0 := (chart_mem_iff hv).mp (by rwa [← point_eq hv])
  have hcoord (k : Fin 3) : AnalyticAt ℂ (fun w => v w k) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt _).comp ha
  apply (((hcoord (j+1)).div (hcoord j) hn).prod
    ((hcoord (j+2)).div (hcoord j) hn)).congr
  filter_upwards [ha.continuousAt.eventually_ne hv] with w hw
  rw [point_eq hw, chart_mk]
  rfl

variable (S : SmoothPatch K p)

theorem disc_transverse (ha : AnalyticAt ℂ v 0)
    (hk : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K)
    (hp : point (v 0) ∈ S.e.target) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (S.e.symm (point (v z))).2 = (S.e.symm (point (v 0))).2 := by
  let u := fun z => S.e.symm (point (v z))
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (point ∘ v) z := by
    filter_upwards [ha.eventually_analyticAt,hk] with z hz h
    exact (continuousAt_point h.choose).comp hz.continuousAt
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) ∈ S.e.target :=
    hc.self_of_nhds.preimage_mem_nhds (S.e.open_target.mem_nhds hp)
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), (u z).2.2 = 0 := by
    filter_upwards [ht,hk] with z hz h
    apply (S.flat _ (S.e.map_target hz)).mp
    rw [S.e.right_inv hz,point_eq h.choose]
    exact h.choose_spec
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasFDerivAt (fun w => (u w).2.1) (0 : ℂ →L[ℝ] ℝ) z := by
    filter_upwards [hc,ht,ht.eventually_nhds,hm.eventually_nhds,hk,
      ha.eventually_analyticAt] with z hcz htz htn hmn hkz haz
    obtain ⟨j,hj⟩ := chart_cover (point (v z))
    have hsj : S.e (u z) ∈ (chart j).source := by
      unfold u
      rwa [S.e.right_inv htz]
    obtain ⟨hH,hG⟩ := S.smooth (u z) (S.e.map_target htz) j hsj
    have hH' := hH.differentiableAt (by simp)
    have hG' := hG.differentiableAt (by simp)
    refine tangent_derivative (chart j ∘ S.e) (S.e.symm ∘ (chart j).symm)
      u z hH' hG' ?_ ?_ ?_ hmn ((S.e.continuousAt_symm htz).comp (f := point ∘ v) hcz)
    · have h₂ : ∀ᶠ y in 𝓝 (u z), S.e y ∈ (chart j).source :=
        (S.e.continuousAt (S.e.map_target htz)).preimage_mem_nhds
          ((chart j).open_source.mem_nhds hsj)
      filter_upwards [h₂,S.e.open_source.eventually_mem (S.e.map_target htz)] with y hy hs
      simp only [Function.comp_apply,(chart j).left_inv hy,S.e.left_inv hs]
    · apply (analytic_projective haz hkz.choose hj).differentiableAt.congr_of_eventuallyEq
      filter_upwards [htn] with w hw
      simp only [Function.comp_apply,u,S.e.right_inv hw]
    · have h2 : (u z).2 = ((u z).2.1,0) := Prod.ext rfl hmn.self_of_nhds
      have h3 : ((u z).1,(u z).2.1,(0 : ℝ)) = u z := Prod.ext rfl h2.symm
      rw [h2]
      exact (S.hol _ _ (by rw [h3]; exact S.e.map_target htz)
        j (by rwa [h3])).differentiableAt
  obtain ⟨r,hr,hd'⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr,hm] with z hz hzm
  refine Prod.ext ?_ (hzm.trans hm.self_of_nhds.symm)
  refine (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun w => (u w).2.1)
    (fun w hw => (hd' hw).differentiableAt.differentiableWithinAt) ?_ hz
    (Metric.mem_ball_self hr)
  intro w hw
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hd' hw).fderiv]

end SmoothPatch
namespace SmoothPatch

/-- One fixed-size plaque disc for every sufficiently small real parameter. -/
structure Tube (S : SmoothPatch K p) where
  r : ℝ
  hr : 0 < r
  j : Fin 3
  src : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ ball (0 : ℝ) r, (z,s,0) ∈ S.e.source
  aff : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ ball (0 : ℝ) r, S.e (z,s,0) ∈ (chart j).source

theorem tube (S : SmoothPatch K p) : Nonempty (Tube S) := by
  obtain ⟨j,hj⟩ := chart_cover p
  have h : ∀ᶠ y in 𝓝 (0 : E), y ∈ S.e.source ∧ S.e y ∈ (chart j).source :=
    (S.e.open_source.eventually_mem S.src).and
      ((S.e.continuousAt S.src).preimage_mem_nhds
        ((chart j).open_source.mem_nhds (by rwa [S.center])))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
  have he (z : ℂ) (hz : z ∈ ball 0 r) (s : ℝ) (ht : s ∈ ball 0 r) :
      dist (z,s,(0 : ℝ)) 0 < r := by
    rw [dist_zero_right,Prod.norm_def,Prod.norm_def,norm_zero]
    exact max_lt (mem_ball_zero_iff.mp hz) (max_lt (mem_ball_zero_iff.mp ht) hr)
  exact ⟨⟨r,hr,j,fun z hz s ht => (hs (he z hz s ht)).1,
    fun z hz s ht => (hs (he z hz s ht)).2⟩⟩

namespace Tube

variable {S : SmoothPatch K p} (T : Tube S) {s : ℝ} {z : ℂ}

def u (s : ℝ) (z : ℂ) : Vec := rep T.j (chart T.j (S.e (z,s,0)))

theorem hol (hs : s ∈ ball 0 T.r) (hz : z ∈ ball 0 T.r) : AnalyticAt ℂ (T.u s) z :=
  (rep_analytic _ _).comp (S.hol _ _ (T.src z hz s hs) T.j (T.aff z hz s hs))

theorem cont (hs : s ∈ ball 0 T.r) (hz : z ∈ ball 0 T.r) :
    ContinuousAt (fun t => T.u t z) s := by
  have h : ContinuousAt (fun t : ℝ => (z,t,(0 : ℝ))) s :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have he := (S.e.continuousAt (T.src z hz s hs)).comp (f := fun t : ℝ => (z,t,0)) h
  have hc := ((chart T.j).continuousAt (T.aff z hz s hs)).comp
    (f := fun t : ℝ => S.e (z,t,0)) he
  exact (continuous_rep T.j).continuousAt.comp (f := fun t : ℝ => chart T.j (S.e (z,t,0))) hc

theorem image (hs : s ∈ ball 0 T.r) (hz : z ∈ ball 0 T.r) :
    ∃ hv : T.u s z ≠ 0, CP2.mk (T.u s z) hv = S.e (z,s,0) :=
  ⟨rep_ne _ _, (chart T.j).left_inv (T.aff z hz s hs)⟩

theorem zero_slice (hol : Differentiable ℂ f)
    (hs : s ∈ ball 0 T.r) (hz : z ∈ ball 0 T.r)
    (h : S.e (z,s,0) ∈ SmoothCore K f) :
    ∀ w ∈ ball (0 : ℂ) T.r, f (T.u s w) = 0 := by
  have hA : AnalyticOnNhd ℂ (f ∘ T.u s) (ball 0 T.r) :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => ((hol _).comp w (T.hol hs hw).differentiableAt).differentiableWithinAt)
      isOpen_ball
  have ha : AnalyticAt ℂ (fun t : ℂ => z+t) 0 := analyticAt_const.add analyticAt_id
  let g := fun t : ℂ => T.u s (z+t)
  have hg : AnalyticAt ℂ g 0 := AnalyticAt.comp (f := fun t : ℂ => z+t)
    (g := T.u s) (by simpa only [add_zero] using T.hol hs hz) ha
  have him : ∃ h : g 0 ≠ 0, CP2.mk (g 0) h = S.e (z,s,0) := by
    simp only [g,add_zero]
    exact T.image hs hz
  obtain ⟨hv,he⟩ := him
  have hk : ∀ᶠ t in 𝓝 (0 : ℂ), g t ∈ cone K := by
    have ht : ∀ᶠ t in 𝓝 (0 : ℂ), z+t ∈ ball 0 T.r :=
      ha.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [add_zero]))
    filter_upwards [ht] with t ht'
    obtain ⟨hn,e⟩ := T.image hs ht'
    refine ⟨hn,?_⟩
    change CP2.mk (T.u s (z+t)) hn ∈ K
    rw [e]
    exact (S.flat _ (T.src _ ht' _ hs)).mpr rfl
  have hc := h.2 g hv he hg hk
  have h0 : (f ∘ T.u s) =ᶠ[𝓝 z] fun _ => 0 := by
    have ht : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
      simpa using (continuousAt_id (x := z)).tendsto.sub_const z
    filter_upwards [ht.eventually hc] with w hw
    simpa only [g,add_sub_cancel,Function.comp_apply] using hw
  exact fun _ hw => hA.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hz h0 hw

theorem mem_core (hom : ∀ (c : ℂ) v, f (c • v) = c ^ n * f v)
    (hs : s ∈ ball 0 T.r) (hz : z ∈ ball 0 T.r)
    (h : ∀ w ∈ ball (0 : ℂ) T.r, f (T.u s w) = 0) :
    S.e (z,s,0) ∈ SmoothCore K f := by
  refine ⟨(S.flat _ (T.src z hz s hs)).mpr rfl,?_⟩
  intro v hv he ha hk
  have h0 : point (v 0) = S.e (z,s,0) := (point_eq hv).trans he
  have ht : point (v 0) ∈ S.e.target := by rw [h0]; exact S.e.map_source (T.src z hz s hs)
  have hy : S.e.symm (point (v 0)) = (z,s,0) := by rw [h0,S.e.left_inv (T.src z hz s hs)]
  have hc : ContinuousAt (point ∘ v) 0 := (continuousAt_point hv).comp ha.continuousAt
  have hm : ∀ᶠ t in 𝓝 (0 : ℂ), point (v t) ∈ S.e.target :=
    hc.preimage_mem_nhds (S.e.open_target.mem_nhds ht)
  have hw : ∀ᶠ t in 𝓝 (0 : ℂ), (S.e.symm (point (v t))).1 ∈ ball 0 T.r :=
    ((S.e.continuousAt_symm ht).comp (f := point ∘ v) hc).fst.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simpa only [Function.comp_apply,hy] using hz))
  filter_upwards [hk,hm,hw,S.disc_transverse ha hk ht] with t hkt hmt hwt heq
  let w := (S.e.symm (point (v t))).1
  have ey : (w,s,(0 : ℝ)) = S.e.symm (point (v t)) :=
    Prod.ext rfl ((congrArg Prod.snd hy).symm.trans heq.symm)
  obtain ⟨hn,hp⟩ := T.image hs hwt
  have ep : CP2.mk (T.u s w) hn = CP2.mk (v t) hkt.choose := by
    refine hp.trans ?_
    change S.e (w,s,0) = _
    rw [ey, S.e.right_inv hmt, point_eq hkt.choose]
  obtain ⟨c,_,ec⟩ := (mk_eq_iff hn hkt.choose).mp ep
  rw [ec,hom,h _ hwt,mul_zero]

/-- A fixed tube contains a relative neighborhood of the chart center. -/
theorem near : ∀ᶠ q in 𝓝 p, q ∈ K →
    (S.e.symm q).1 ∈ ball (0 : ℂ) T.r ∧ (S.e.symm q).2.1 ∈ ball (0 : ℝ) T.r ∧
    S.e ((S.e.symm q).1,(S.e.symm q).2.1,0) = q := by
  have hp : p ∈ S.e.target := (congrArg (fun y => y ∈ S.e.target) S.center).mp (S.e.map_source S.src)
  have he : S.e.symm p = 0 := (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  have hc := S.e.continuousAt_symm hp
  have hz : ∀ᶠ q in 𝓝 p, (S.e.symm q).1 ∈ ball (0 : ℂ) T.r :=
    hc.fst.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [he]; exact mem_ball_self T.hr))
  have hs : ∀ᶠ q in 𝓝 p, (S.e.symm q).2.1 ∈ ball (0 : ℝ) T.r :=
    hc.snd.fst.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [he]; exact mem_ball_self T.hr))
  filter_upwards [hz,hs,S.e.open_target.eventually_mem hp] with q hq hq' ht
  intro hqK
  have h := (S.flat _ (S.e.map_target ht)).mp (by rwa [S.e.right_inv ht])
  have e : ((S.e.symm q).1,(S.e.symm q).2.1,(0 : ℝ)) = S.e.symm q :=
    Prod.ext rfl (Prod.ext rfl h.symm)
  exact ⟨hq,hq', (congrArg S.e e).trans (S.e.right_inv ht)⟩

end Tube

theorem core_of_slice (S : SmoothPatch K p)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ n * f w)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hv : v z ≠ 0, CP2.mk (v z) hv = S.slice z)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) : p ∈ SmoothCore K f := by
  refine ⟨S.base ▸ S.in_set.self_of_nhds, ?_⟩
  intro u hu heq ha hk
  have h0 : point (u 0) = p := (point_eq hu).trans heq
  have hp : point (u 0) ∈ S.e.target := by
    rw [h0]
    exact (congrArg (fun y => y ∈ S.e.target) S.center).mp (S.e.map_source S.src)
  have hy : S.e.symm (point (u 0)) = 0 := by
    rw [h0]
    exact (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  have hc : ContinuousAt (point ∘ u) 0 := (continuousAt_point hu).comp ha.continuousAt
  have hm : ∀ᶠ t in 𝓝 (0 : ℂ), point (u t) ∈ S.e.target :=
    hc.preimage_mem_nhds (S.e.open_target.mem_nhds hp)
  have ht : Tendsto (fun t => (S.e.symm (point (u t))).1) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,hy] using
      ((S.e.continuousAt_symm hp).comp (f := point ∘ u) hc).fst.tendsto
  filter_upwards [hk,hm,ht.eventually he,ht.eventually hz,S.disc_transverse ha hk hp]
    with t hkt hmt he' hz' htr
  let w := (S.e.symm (point (u t))).1
  have ey : (w,(0 : ℝ),(0 : ℝ)) = S.e.symm (point (u t)) :=
    Prod.ext rfl ((congrArg Prod.snd hy).symm.trans htr.symm)
  obtain ⟨hn,es⟩ := he'
  have ep : CP2.mk (v w) hn = CP2.mk (u t) hkt.choose := by
    refine es.trans ?_
    change S.e (w,0,0) = _
    rw [ey,S.e.right_inv hmt,point_eq hkt.choose]
  obtain ⟨c,_,ec⟩ := (mk_eq_iff hn hkt.choose).mp ep
  rw [ec,hom,hz',mul_zero]

end SmoothPatch

theorem SmoothLeviFlat.core_closed (h : SmoothLeviFlat K) (hol : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) v, f (c • v) = c ^ n * f v) : IsClosed (SmoothCore K f) := by
  apply isClosed_of_closure_subset
  intro p hp
  have hpK : p ∈ K := closure_minimal (show SmoothCore K f ⊆ K from fun _ hx => hx.1)
    h.compact.isClosed hp
  obtain ⟨S⟩ := h.patches p hpK
  obtain ⟨T⟩ := S.tube
  have ht : p ∈ S.e.target :=
    (congrArg (fun y => y ∈ S.e.target) S.center).mp (S.e.map_source S.src)
  have he : S.e.symm p = 0 := (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  have h0 (w : ℂ) (hw : w ∈ ball 0 T.r) : f (T.u 0 w) = 0 := by
    have hl : Tendsto (fun q => (S.e.symm q).2.1) (𝓝 p) (𝓝 0) := by
      simpa only [he] using (S.e.continuousAt_symm ht).snd.fst.tendsto
    have hc := (hol.continuous.continuousAt.comp
      (f := fun s => T.u s w) (T.cont (mem_ball_self T.hr) hw)).tendsto.comp hl
    apply tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
    refine ((mem_closure_iff_frequently.mp hp).and_eventually T.near).mono ?_
    intro q hq
    obtain ⟨hz,hs,hq'⟩ := hq.2 hq.1.1
    exact T.zero_slice hol hs hz (by rw [hq']; exact hq.1) w hw
  exact (congrArg (fun y => y ∈ SmoothCore K f) S.center).mp
    (T.mem_core hom (mem_ball_self T.hr) (mem_ball_self T.hr) h0)

theorem SmoothLeviFlat.core_retains (h : SmoothLeviFlat K) (hol : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) v, f (c • v) = c ^ n * f v) :
    RetainsDiscs K (SmoothCore K f) := by
  rintro v ⟨hv,hc⟩ ha hk
  let p := point (v 0)
  have hp : p ∈ SmoothCore K f := by unfold p; rwa [point_eq hv]
  obtain ⟨S⟩ := h.patches p hp.1
  obtain ⟨T⟩ := S.tube
  have ht : p ∈ S.e.target :=
    (congrArg (fun y => y ∈ S.e.target) S.center).mp (S.e.map_source S.src)
  have he : S.e.symm p = 0 := (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  have h0 := T.zero_slice hol (mem_ball_self T.hr) (mem_ball_self T.hr)
    ((congrArg (fun y => y ∈ SmoothCore K f) S.center).mpr hp)
  have hl : Tendsto (point ∘ v) (𝓝 (0 : ℂ)) (𝓝 p) :=
    ((continuousAt_point hv).comp ha.continuousAt).tendsto
  filter_upwards [hk,hl.eventually T.near,S.disc_transverse ha hk ht] with z hz hn hs
  have hzk : point (v z) ∈ K := by rw [point_eq hz.choose]; exact hz.choose_spec
  obtain ⟨hw,_,eq⟩ := hn hzk
  have hy : (S.e.symm (point (v z))).2.1 = 0 :=
    congrArg Prod.fst (hs.trans (congrArg Prod.snd he))
  simp only [Function.comp_apply,hy] at eq
  refine ⟨hz.choose, ?_⟩
  rw [← point_eq hz.choose,← eq]
  exact T.mem_core hom (mem_ball_self T.hr) hw h0

theorem SmoothLeviFlat.core_discs (h : SmoothLeviFlat K) (hol : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) v, f (c • v) = c ^ n * f v) : HasDiscs (SmoothCore K f) :=
  h.discs.restrict (fun _ hp => hp.1) (h.core_retains hol hom)

theorem SmoothCore.zero : ∀ v ∈ cone (SmoothCore K f), f v = 0 := by
  rintro v ⟨hv,h⟩
  exact (h.2 (fun _ => v) hv rfl analyticAt_const
    (Eventually.of_forall fun _ => ⟨hv,h.1⟩)).self_of_nhds

theorem SmoothLeviFlat.core_zero (_h : SmoothLeviFlat K) (_hol : Differentiable ℂ f)
    (_hom : ∀ (c : ℂ) v, f (c • v) = c ^ n * f v) :
    ∀ v ∈ cone (SmoothCore K f), f v = 0 := SmoothCore.zero

end Levi.CP2
