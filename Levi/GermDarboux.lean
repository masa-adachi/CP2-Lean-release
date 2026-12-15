import Mathlib.Analysis.Calculus.Deriv.Prod
import Levi.AlgebraicObstruction
import Levi.DiscFactor
import Levi.Reduced

/-!
# From a single tangent germ to a global invariant curve

The germ may be ramified, and no assumption concerns its closure. Its
lift and velocity are linearly independent at arbitrarily near parameters.
The form and the differential of the irreducible equation annihilate both
vectors, hence their minors vanish. Infinite intersection gives divisibility,
and the Darboux identities imply invariance on all regular plaques.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox MvPolynomial

variable {d q : ℕ} {I : Type*} {B : Boxes P I} {F : Form d}
    {v : ℂ → Vec} {p : P} {G H : MvPolynomial (Fin 3) ℂ}

/-- If two covectors on ℂ³ annihilate two independent vectors then every
two by two minor vanishes. -/
private theorem minor_zero (a b u w : Vec) (hu : u ≠ 0) (hw : ¬ ∃ c : ℂ, w = c • u)
    (hau : ∑ l, a l * u l = 0) (haw : ∑ l, a l * w l = 0)
    (hbu : ∑ l, b l * u l = 0) (hbw : ∑ l, b l * w l = 0)
    (i j : Fin 3) : a i * b j - a j * b i = 0 := by
  by_cases he : i = j
  · rw [he,sub_self]
  by_contra hn
  obtain ⟨k,hik,hjk,hall⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ ∀ l : Fin 3, l=i ∨ l=j ∨ l=k := by
    revert he
    fin_cases i <;> fin_cases j <;> decide
  have hsum (x : Vec) : ∑ l, x l = x i + x j + x k := by
    have hs : Finset.univ = ({i,j,k} : Finset (Fin 3)) := by
      ext l
      simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hall l
    rw [hs,Finset.sum_insert (by simp [he,hik]),Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton,add_assoc]
  have hz (x : Vec) (ha : ∑ l, a l * x l = 0) (hb : ∑ l, b l * x l = 0)
      (hx : x k = 0) : x = 0 := by
    rw [hsum,hx,mul_zero,add_zero] at ha hb
    funext l
    rcases hall l with rfl|rfl|rfl
    · apply (mul_eq_zero.mp (show (a l * b j - a j * b l) * x l = 0 by
        linear_combination b j * ha - a j * hb)).resolve_left hn
    · apply (mul_eq_zero.mp (show (a i * b l - a l * b i) * x l = 0 by
        linear_combination a i * hb - b i * ha)).resolve_left hn
    · exact hx
  have huk : u k ≠ 0 := fun hh => hu (hz u hau hbu hh)
  let c := w k / u k
  have hlin (y : Vec) (hy : ∑ l, y l * u l = 0) (hy' : ∑ l, y l * w l = 0) :
      ∑ l, y l * (w - c • u) l = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (y _) c]
    rw [← Finset.mul_sum,hy,hy',mul_zero,sub_zero]
  exact hw ⟨c, sub_eq_zero.mp (hz _ (hlin a hau haw) (hlin b hbu hbw)
    (by simp [c,div_mul_cancel₀ _ huk]))⟩

private theorem locally_const_ratio {f : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f 0 z) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = f 0 := by
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  refine (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun y hy => (hd hy).differentiableAt.differentiableWithinAt) ?_ hz
    (Metric.mem_ball_self hr)
  intro y hy
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hd hy).hasFDerivAt.fderiv]
  ext
  simp

/-- Nonconstant projective germs need not be immersed at zero. -/
theorem frequent_nonradial (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), ¬ ∃ c : ℂ, deriv v z = c • v z := by
  by_contra hb
  simp only [not_frequently,not_not] at hb
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have hcoord (j : Fin 3) : AnalyticAt ℂ (fun z => v z j) 0 :=
    (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _ |>.comp (f := v) ha
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), v z i ≠ 0 := (hcoord i).continuousAt.eventually_ne hi
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, v z j / v z i = v 0 j / v 0 i := by
    apply eventually_all.mpr
    intro j
    let f := fun z => v z j / v z i
    have hf : AnalyticAt ℂ f 0 := (hcoord j).div (hcoord i) hi
    have hderiv : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z = 0 := by
      apply hf.deriv.frequently_zero_iff_eventually_zero.mp
      apply Eventually.frequently
      filter_upwards [hb,(hn.and ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
        with z hz hz'
      obtain ⟨c,hc⟩ := hz
      have hd := hasDerivAt_pi.mp hz'.2.differentiableAt.hasDerivAt
      change deriv (fun z => v z j / v z i) z = 0
      rw [((hd j).div (hd i) hz'.1).deriv,hc,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,mul_assoc,mul_left_comm (v z j) c,sub_self,zero_div]
    apply locally_const_ratio (f := f)
    filter_upwards [hderiv,hf.eventually_analyticAt] with z hz hfa
    exact hz ▸ hfa.differentiableAt.hasDerivAt
  apply hnc
  filter_upwards [he,hn] with z hze hzn
  have hnz := nonzero_of_coord hzn
  rw [point_eq hnz,point_eq hv,eq_comm,mk_eq_iff]
  refine ⟨v z i / v 0 i,div_ne_zero hzn hi,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm (v z i)]
  exact (div_eq_div_iff hzn hi).mp (hze j)

private theorem divides_germ {n m : ℕ} (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0)) (hir : Irreducible G)
    (hg : ∀ (c : ℂ) u, eval (c • u) G = c ^ n * eval u G)
    (hh : ∀ (c : ℂ) u, eval (c • u) H = c ^ m * eval u H)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) G = 0) (hhz : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) H = 0) :
    G ∣ H := by
  apply hir.dvd_or_isRelPrime.resolve_right
  intro cop
  let K := Least.locus G ∩ Least.locus H
  have hf : K.Finite := by
    apply finite_common_zeros cop
    · rintro w ⟨hw,hw',_⟩
      exact (Least.mk_locus hg hw).mp hw'
    · rintro w ⟨hw,_,hw'⟩
      exact (Least.mk_locus hh hw).mp hw'
  have hc : ContinuousAt (fun z => point (v z)) 0 := (continuousAt_point hv).comp ha.continuousAt
  have havoid : ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) ∉ K \ {point (v 0)} :=
    hc.preimage_mem_nhds (hf.diff.isClosed.isOpen_compl.mem_nhds (by simp))
  apply hnc
  filter_upwards [havoid,ha.continuousAt.eventually_ne hv,hz,hhz] with z hn hw hz' hh'
  by_contra hne
  apply hn
  refine ⟨?_,hne⟩
  rw [point_eq hw]
  exact ⟨(Least.mk_locus hg hw).mpr hz',(Least.mk_locus hh hw).mpr hh'⟩

/-- An irreducible equation containing one tangent germ is Darboux,
including at points outside the original disc. -/
theorem Form.darboux_of_germ (F : Form d) (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0))
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, F.A (v z) j * deriv v z j) = 0)
    (hir : Irreducible G)
    (hom : ∀ (c : ℂ) u, eval (c • u) G = c ^ (q+1) * eval u G)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) G = 0) :
    Darboux F (fun u => eval u G) := by
  let g := fun u : Vec => eval u G
  have hg : ∀ u, AnalyticAt ℂ g u := Levi.EntirePolynomial.eval_analyticAt G
  intro i j
  let X := fun u : Vec => F.A u i * grad g u j - F.A u j * grad g u i
  have hd : Differentiable ℂ X :=
    ((F.entire i).mul (differentiable_pi.mp (grad_diff hg) j)).sub
      ((F.entire j).mul (differentiable_pi.mp (grad_diff hg) i))
  have hx (c : ℂ) (u : Vec) : X (c • u) = c ^ (d+1+q) * X u := by
    simp only [X,F.hom,grad_hom hg hom,Pi.smul_apply,smul_eq_mul,pow_add]
    ring
  obtain ⟨H,hH⟩ := Levi.EntirePolynomial.exists_eval X hd hx
  have hhom (c : ℂ) (u : Vec) : eval (c • u) H = c ^ (d+1+q) * eval u H := by
    rw [hH,hx,hH]
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), eval (v z) H = 0 := by
    have hH' : AnalyticAt ℂ (fun z => eval (v z) H) 0 :=
      (EntirePolynomial.eval_analyticAt H (v 0)).comp (f := v) ha
    apply hH'.frequently_zero_iff_eventually_zero.mp
    have hs := (ht.and (hz.eventually_nhds.and
      (ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne hv))))
    apply ((frequent_nonradial ha hv hnc).and_eventually
      (hs.filter_mono nhdsWithin_le_nhds)).mono
    rintro z ⟨hn,ht',hz',ha',hv'⟩
    rw [hH]
    apply minor_zero _ _ _ _ hv' hn (F.radial _) ht'
    · rw [grad_euler hg hom, show g (v z) = 0 from hz'.self_of_nhds,mul_zero]
    · rw [← grad_apply]
      exact ((hg _).differentiableAt.hasFDerivAt.comp_hasDerivAt z
        ha'.differentiableAt.hasDerivAt).unique
          ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hz')
  obtain ⟨J,hJ⟩ := divides_germ ha hv hnc hir hom hhom hz hzero
  refine ⟨fun u => eval u J,Levi.EntirePolynomial.eval_analyticAt J,?_⟩
  intro u
  change X u = _
  rw [← hH,hJ,map_mul,mul_comm]

/-- The local equation may be reducible and need not cut out a smooth curve. -/
theorem Presents.curve_of_germ (h : Presents F B) (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0))
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, F.A (v z) j * deriv v z j) = 0)
    (f : Vec → ℂ) (hf : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ q * f w) (hne : ∃ w, f w ≠ 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) : HasInvariantCurve B := by
  obtain ⟨n,G,hir,hG,hzG⟩ := disc_factor hv ha f hf hom hne hz
  have hd : Differentiable ℂ (fun w => eval w G) :=
    fun w => (EntirePolynomial.eval_analyticAt G w).differentiableAt
  apply h.curve_of_darboux hd hG _ (F.darboux_of_germ ha hv hnc ht hir hG hzG)
  by_contra! he
  exact hir.ne_zero (MvPolynomial.funext (fun w => (he w).trans (map_zero (eval w)).symm))

/-- The local parametrization of a plaque, lifted with its tangency identity. -/
theorem Presents.plaque_germ (h : Presents F B) {i : I} (hi : p ∈ (B.e i).source) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ point (v 0) = p ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone (B.atlas.leaf p)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = (B.e i).symm ((B.e i p).1 + z,(B.e i p).2)) ∧
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0)) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, F.A (v z) j * deriv v z j) = 0 := by
  obtain ⟨u,ha,he⟩ := h.hol i p hi
  let γ := fun z : ℂ => ((B.e i p).1 + z,(B.e i p).2)
  let V := u ∘ γ
  have hz : γ 0 = B.e i p := by simp [γ]
  have hg : AnalyticAt ℂ γ 0 := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have hV : AnalyticAt ℂ V 0 := AnalyticAt.comp (f := γ) (by rwa [hz]) hg
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i p)) := hz ▸ hg.continuousAt
  have hm := ht.eventually he
  obtain ⟨hv,hvp⟩ := hm.self_of_nhds
  have heq : point (V 0) = p := (point_eq hv).trans (hvp.trans
    (by rw [hz,(B.e i).left_inv hi]))
  have him : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ (B.e i).target :=
    ht ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), point (V z) = (B.e i).symm (γ z) := by
    filter_upwards [hm] with z hzm
    obtain ⟨hn,he'⟩ := hzm
    exact (point_eq hn).trans he'
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), B.e i (point (V z)) = γ z := by
    filter_upwards [him,hs] with z hzt hze
    rw [hze,(B.e i).right_inv hzt]
  refine ⟨V,hV,hv,heq,?_,hs,?_,?_⟩
  · filter_upwards [hm,him] with z hzm hzt
    obtain ⟨hn,he'⟩ := hzm
    refine ⟨hn,?_⟩
    simp only [V,Function.comp_apply,he']
    refine B.atlas.step_leaf ⟨i,hi,(B.e i).map_target hzt,?_⟩
    change (B.e i p).2 = (B.e i ((B.e i).symm (γ z))).2
    rw [(B.e i).right_inv hzt]
  · intro hc
    have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 := by
      filter_upwards [hc,hb] with z hzc hzb
      rw [hzc,heq] at hzb
      exact add_eq_left.mp (congrArg Prod.fst hzb.symm)
    obtain ⟨z,hne,hz0⟩ := (eventually_mem_nhdsWithin.and
      (h0.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
    exact hne hz0
  · have ht' : ∀ᶠ z in 𝓝 (0 : ℂ), B.t i (point (V z)) = (B.e i p).2 :=
      hb.mono fun z hh => show (B.e i (point (V z))).2 = (γ z).2 from congrArg Prod.snd hh
    filter_upwards [hm,him,hs,ht'.eventually_nhds,hV.eventually_analyticAt]
      with z hzm hzt hzs hzt' hza
    obtain ⟨hn,_⟩ := hzm
    have hin : point (V z) ∈ (B.e i).source := by rw [hzs]; exact (B.e i).map_target hzt
    obtain ⟨a,hne,hd⟩ := h.differential i (V z) hn hin
    have hzero := (hd V z _ rfl hza.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_const z (B.e i p).2).congr_of_eventuallyEq hzt')
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- An algebraic germ on any one regular plaque gives a global invariant curve. -/
theorem Presents.curve_of_plaque (h : Presents F B) {i : I} (hi : p ∈ (B.e i).source)
    (f : Vec → ℂ) (hf : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ q * f w) (hne : ∃ w, f w ≠ 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z,(B.e i p).2) ∈ zeros f) :
    HasInvariantCurve B := by
  obtain ⟨v,ha,hv,_,_,he,hnc,ht⟩ := h.plaque_germ hi
  apply h.curve_of_germ ha hv hnc ht f hf hom hne
  filter_upwards [hz,he,ha.continuousAt.eventually_ne hv] with z hzf hze hn
  apply (mem_zero_scalar hom hn).mp
  rw [← point_eq hn,hze]
  exact hzf

/-- Without an invariant algebraic curve, every point in the regular
locus lies on a projectively Zariski dense plaque germ. -/
theorem Presents.typical_leaf_at (h : Presents F B) (hno : ¬ HasInvariantCurve B)
    (hp : B.atlas.regular p) :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ point (v 0) = p ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone (B.atlas.leaf p)) ∧
      (∀ (q : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) w, f (c • w) = c ^ (q+1) * f w) →
        (∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) → ∀ w, f w = 0) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨v,ha,hv,he,hin,_,hnc,ht⟩ := h.plaque_germ hi
  refine ⟨v,ha,hv,he,hin,?_⟩
  intro q f hf hom hz w
  exact by_contra fun hw => hno (h.curve_of_germ ha hv hnc ht f hf hom ⟨w,hw⟩ hz)

/-- A single nontrivial germ of an algebraic leaf controls all leaf closures. -/
theorem Presents.closures_of_germ (h : Presents F B) (ha : AnalyticAt ℂ v 0) (hv : v 0 ≠ 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = point (v 0))
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ j, F.A (v z) j * deriv v z j) = 0)
    (f : Vec → ℂ) (hf : Differentiable ℂ f)
    (hom : ∀ (c : ℂ) w, f (c • w) = c ^ q * f w) (hne : ∃ w, f w ≠ 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = 0) :
    ∀ x, B.atlas.regular x → (closure (B.atlas.leaf x) ∩ B.atlas.singular).Nonempty :=
  h.closure_of_curve (h.curve_of_germ ha hv hnc ht f hf hom hne hz)

/-- A reduced presentation has an invariant algebraic curve exactly when
one regular leaf fails to be Zariski dense. In the forward direction
one can choose the leaf through a point on a line missing all singularities. -/
theorem Presents.invariant_iff_leaf (h : Presents F B) (hr : F.Reduced) :
    HasInvariantCurve B ↔ ∃ p, B.atlas.regular p ∧ ¬ DenseCone (B.atlas.leaf p) := by
  constructor
  · rintro ⟨n,g,hg,hom,⟨w,hw⟩,hs⟩
    obtain ⟨L,hL⟩ := avoid_finite (h.finite_singular hr)
    obtain ⟨u,hu,hl,hz⟩ := Levi.LineZero.homogeneous_zero g hg hom L
    refine ⟨CP2.mk u hu,by_contra fun hn => hL u ⟨hu,hn⟩ hl,?_⟩
    intro hd
    apply hw
    apply hd n g hg hom _ w
    rintro y ⟨hy,hy'⟩
    exact (mem_zero_scalar hom hy).mp (hs ((mem_zero_scalar hom hu).mpr hz) hy')
  · rintro ⟨p,hp,hn⟩
    refine Classical.byContradiction ?_
    intro he
    obtain ⟨v,_,_,_,hin,hd⟩ := h.typical_leaf_at he hp
    apply hn
    intro n g hg hom hz
    exact hd n g hg hom (hin.mono fun _ hk => hz _ hk)

end Levi.CP2
