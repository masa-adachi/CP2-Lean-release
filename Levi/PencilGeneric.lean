import Levi.PencilCount
import Levi.Smooth
import Levi.Isolated
import Levi.ProjectiveTools
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Choosing a pencil away from specified incidence loci

For a proper compact regular saturated set and a reduced homogeneous form,
choose a noninflectional center in the complement. Its tangent line misses
all singularities, every pencil member contains at most one singularity,
and the center can avoid any further finite collection of lines.

The two relevant incidence conditions are different. To avoid a specified
line we use its linear equation in the center variable. To keep the tangent
line away from a specified point we use the polar of that point.

Sard’s theorem on the six-real-dimensional cone yields a regular value of
the Gauss map. For a smooth Levi-flat the lifted hypersurface also has null
image. This gives a distinguished transverse fiber with all contacts simple.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.CP2.ConeMetric Levi.FlowBox Filter Topology Set Module Submodule

variable {d : ℕ} {F : Form d} {v w u : Vec}
  {ι : Type*} {B : Boxes P ι} {K : Set P}

/-- A polar vanishing everywhere would force every line containing its
pole to be invariant. It suffices to use one such line. -/
theorem polar_nonzero (hn : ∀ L, ¬ F.Invariant L) {x : Vec} (hx : x ≠ 0)
    {a : Vec} (ha : a ≠ 0) (hr : F.A a ≠ 0) :
    ∃ y, pairing F y x ≠ 0 := by
  by_contra h
  have hz (y : Vec) : pairing F y x = 0 := by_contra fun he => h ⟨y,he⟩
  obtain ⟨_,_,frame,_⟩ := regular_frame ha hr
  obtain ⟨b,hb⟩ := lineFrame_at frame.ne hx (by rw [tangentLine_apply,hz])
  have hf := (hb.finite_contacts (hn _)).2
  have he : {z | contact F b x z = 0} = univ := eq_univ_of_forall fun z => hz _
  rw [he] at hf
  exact Set.infinite_univ hf

/-- The simultaneous nonzero set is open and dense for a finite family
of nontrivial holomorphic equations on the cone. -/
theorem avoid_equations {I : Type*} [Finite I] (f : I → Vec → ℂ)
    (hf : ∀ i v, AnalyticAt ℂ (f i) v) (hne : ∀ i, ∃ v, f i v ≠ 0) :
    IsOpen {v | ∀ i, f i v ≠ 0} ∧ Dense {v | ∀ i, f i v ≠ 0} := by
  have ho (i : I) : IsOpen {v | f i v ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun v => (hf i v).continuousAt)
      continuous_const
  have hd (i : I) : Dense {v | f i v ≠ 0} := by
    refine dense_iff_inter_open.mpr ?_
    rintro U hU ⟨x,hx⟩
    by_contra h
    have hz : f i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with v hv
      exact by_contra fun h' => h ⟨v,hv,h'⟩
    have hhol : AnalyticOnNhd ℂ (f i) univ := fun v _ => hf i v
    obtain ⟨v,hv⟩ := hne i
    exact hv (congrFun (hhol.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz) v)
  rw [show {v | ∀ i, f i v ≠ 0} = ⋂ i, {v | f i v ≠ 0} by ext; simp]
  exact ⟨isOpen_iInter_of_finite ho,dense_iInter_of_isOpen ho hd⟩

theorem avoid_lines {I : Type*} [Finite I] (L : I → Vec →L[ℂ] ℂ)
    (hL : ∀ i, L i ≠ 0) :
    IsOpen {v | ∀ i, L i v ≠ 0} ∧ Dense {v | ∀ i, L i v ≠ 0} := by
  apply avoid_equations (fun i => L i) (fun i v => (L i).analyticAt v)
  intro i
  by_contra h
  exact hL i (ContinuousLinearMap.ext fun v => by_contra fun hv => h ⟨v,hv⟩)

theorem avoid_polars (hn : ∀ L, ¬ F.Invariant L)
    {a : Vec} (ha : a ≠ 0) (hr : F.A a ≠ 0)
    {I : Type*} [Finite I] (x : I → Vec) (hx : ∀ i, x i ≠ 0) :
    IsOpen {v | ∀ i, pairing F v (x i) ≠ 0} ∧ Dense {v | ∀ i, pairing F v (x i) ≠ 0} := by
  apply avoid_equations (fun i v => pairing F v (x i)) _ (fun i => polar_nonzero hn (hx i) ha hr)
  intro i v
  exact Finset.analyticAt_sum _ fun j _ => (F.analytic j v).mul analyticAt_const

/-- A point of the complement can be chosen to meet any additional dense
open condition on homogeneous representatives. -/
theorem normalized_center_in_open (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) {U : Set Vec} (ho : IsOpen U) (hd : Dense U) :
    ∃ v ∈ U, v ≠ 0 ∧ point v ∉ K ∧ ∃ w u, NormalizedCenter F v w u := by
  obtain ⟨a,ha,hout,w,u,hc⟩ := normalized_center_off h hK hp
  have hr : F.A a ≠ 0 := by
    have hg := hc.regular
    change pairing F (centeredMap a w u ![0,0,1]) u ≠ 0 at hg
    intro hz
    exact hg (by simp [centeredMap_apply,pairing,hz])
  let D := {v : Vec | v ≠ 0 ∧ point v ∉ K ∧ F.A v ≠ 0}
  have hD (v : Vec) (hv : v ∈ D) : D ∈ 𝓝 v :=
    inter_mem (continuousAt_id.eventually_ne (show id v ≠ 0 from hv.1))
      (inter_mem ((continuousAt_point hv.1).preimage_mem_nhds
        (hK.compact.isClosed.isOpen_compl.mem_nhds hv.2.1))
        ((F.diff v).continuousAt.eventually_ne hv.2.2))
  obtain ⟨x,hx,hxd⟩ := hd.inter_nhds_nonempty (hD a ⟨ha,hout,hr⟩)
  obtain ⟨v,hv,w',u',hc'⟩ := normalized_center_near (no_invariant_line h hK)
    hxd.1 hxd.2.2 (inter_mem (ho.mem_nhds hx) (hD x hxd))
  exact ⟨v,hv.1,hv.2.1,hv.2.2.1,w',u',hc'⟩

/-- Choose a normalized center avoiding prescribed lines and with tangent
line avoiding prescribed points. The two finite lists may be empty. -/
theorem normalized_center_avoiding (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) {I J : Type*} [Finite I] [Finite J]
    (L : I → Vec →L[ℂ] ℂ) (hL : ∀ i, L i ≠ 0)
    (x : J → Vec) (hx : ∀ j, x j ≠ 0) :
    ∃ v w u, v ≠ 0 ∧ point v ∉ K ∧ NormalizedCenter F v w u ∧
      (∀ i, L i v ≠ 0) ∧ ∀ j, pairing F v (x j) ≠ 0 := by
  obtain ⟨q,hq⟩ := hK.nonempty
  obtain ⟨a,ha,rfl⟩ := mk_surjective q
  obtain ⟨ho,hd⟩ := avoid_lines L hL
  obtain ⟨ho',hd'⟩ := avoid_polars (no_invariant_line h hK) ha
    ((h.regular a ha).mp (hK.regular hq)) x hx
  obtain ⟨v,hv,h₀,h₁,w,u,hc⟩ := normalized_center_in_open h hK hp
    (ho.inter ho') (hd.inter_of_isOpen_left hd' ho)
  exact ⟨v,w,u,h₀,h₁,hc,hv.1,hv.2⟩

/-- A homogeneous equation containing the span of a pair, also available
when the two representatives happen to be proportional. -/
theorem equation_through_pair (p q : Vec) :
    ∃ L : Vec →L[ℂ] ℂ, L ≠ 0 ∧ L p = 0 ∧ L q = 0 := by
  have hlt : span ℂ {p,q} < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hr := finrank_range_le_card (R := ℂ) ![p,q]
    rw [Set.finrank,Matrix.range_cons_cons_empty,he,finrank_top,finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at hr
    omega
  obtain ⟨L,hL,hs⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨L.toContinuousLinearMap,?_,?_,?_⟩
  · intro h₀
    exact hL (LinearMap.ext fun v => DFunLike.congr_fun h₀ v)
  · exact LinearMap.mem_ker.mp (hs (subset_span (by simp)))
  · exact LinearMap.mem_ker.mp (hs (subset_span (by simp)))

/-! ## The Gauss map on the homogeneous cone -/

open MeasureTheory

theorem gauss_deriv_apply (F : Form d) (v w : Vec) (j : Fin 3) :
    fderiv ℂ F.A v w j = fderiv ℂ (fun x => F.A x j) v w := by
  exact (DFunLike.congr_fun (((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).hasFDerivAt.comp
    v (F.diff v).hasFDerivAt).fderiv) w).symm

theorem gauss_deriv_hom (F : Form d) (c : ℂ) (v w : Vec) :
    fderiv ℂ F.A (c • v) w = c^d • fderiv ℂ F.A v w := by
  funext j
  rw [Pi.smul_apply,gauss_deriv_apply,gauss_deriv_apply,grad_apply,grad_apply,
    grad_hom (F.analytic j) (fun a b => F.hom a b j)]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem gauss_deriv_radial (F : Form d) (v : Vec) :
    fderiv ℂ F.A v v = ((d+1 : ℕ) : ℂ) • F.A v := by
  funext j
  rw [Pi.smul_apply,gauss_deriv_apply,grad_apply]
  exact grad_euler (F.analytic j) (fun a b => F.hom a b j) v

/-- Differentiating Euler horizontality gives the relation between a
variation of the conormal and a displacement of the base point. -/
theorem radial_jet (F : Form d) (v w : Vec) :
    (∑ i, fderiv ℂ F.A v w i * v i) + pairing F v w = 0 := by
  have h := HasFDerivAt.sum (u := Finset.univ) (fun j _ =>
    ((F.entire j v).hasFDerivAt.mul (differentiableAt_apply j v).hasFDerivAt))
  have hz := h.unique ((hasFDerivAt_const (0 : ℂ) v).congr_of_eventuallyEq
    (Eventually.of_forall F.radial))
  have he := DFunLike.congr_fun hz w
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply,
    show ∀ j : Fin 3, fderiv ℂ (fun x : Vec => x j) v =
      (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ) from fun j =>
        (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).hasFDerivAt.fderiv,
    ContinuousLinearMap.proj_apply,Finset.sum_add_distrib] at he
  simp only [gauss_deriv_apply,pairing]
  rw [add_comm]
  simpa only [mul_comm] using he

/-- In homogeneous coordinates the determinant criterion requires the
radial derivative as well as the noninflection condition. -/
theorem gauss_injective_of_simple (frame : LineFrame (tangentLine F v) v w)
    (hr : F.A v ≠ 0) (hs : firstJet F v w w ≠ 0) :
    Function.Injective (fderiv ℂ F.A v) := by
  have hker (x : Vec) (hx : fderiv ℂ F.A v x = 0) : x = 0 := by
    have ht : tangentLine F v x = 0 := by
      simpa [hx,tangentLine_apply] using radial_jet F v x
    obtain ⟨a,b,rfl⟩ := frame.span ht
    rw [map_add,map_smul,map_smul,gauss_deriv_radial,smul_smul] at hx
    have h := congrArg (fun q : Vec => ∑ i, q i * w i) hx
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h
    have hw : pairing F v w = 0 := by rw [← tangentLine_apply]; exact frame.right
    simp only [gauss_deriv_apply] at h
    change a * (↑(d+1) * pairing F v w) + b * firstJet F v w w = 0 at h
    rw [hw,mul_zero,mul_zero,zero_add] at h
    have hb := (mul_eq_zero.mp h).resolve_right hs
    rw [hb,zero_smul,add_zero] at hx
    have ha := (mul_eq_zero.mp ((smul_eq_zero.mp hx).resolve_right hr)).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
    rw [ha,hb,zero_smul,zero_smul,add_zero]
  exact fun x y h => sub_eq_zero.mp (hker _ (by rw [map_sub,h,sub_self]))

theorem gauss_open_of_simple (frame : LineFrame (tangentLine F v) v w)
    (hr : F.A v ≠ 0) (hs : firstJet F v w w ≠ 0) :
    Filter.map F.A (𝓝 v) = 𝓝 (F.A v) := by
  have hi : Function.Injective (fderiv ℂ F.A v).toLinearMap :=
    gauss_injective_of_simple frame hr hs
  let T := (LinearEquiv.ofBijective (fderiv ℂ F.A v).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have ha : AnalyticAt ℂ F.A v :=
    AnalyticAt.pi (f := fun j x => F.A x j) fun j => F.analytic j v
  have h : HasStrictFDerivAt F.A (T : Vec →L[ℂ] Vec) v := ha.hasStrictFDerivAt
  exact h.map_nhds_eq_of_equiv

/-- Critical values of the Gauss map on the cone have zero Lebesgue measure. -/
def gaussCritical (F : Form d) := {x | ¬Function.Injective (fderiv ℂ F.A x)}

theorem gauss_critical_null (F : Form d) : volume (F.A '' gaussCritical F) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (fderiv ℂ F.A x).restrictScalars ℝ)
    (fun x _ => ((F.diff x).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  by_contra hn
  apply hx
  exact (((fderiv ℂ F.A x).restrictScalars ℝ).toLinearMap.equivOfDetNeZero hn).injective

/-- An invertible derivative of the lifted Gauss map rules out multiple
contact in any nonradial tangent direction. -/
theorem simple_of_gauss_injective (frame : LineFrame (tangentLine F v) v w)
    (hr : F.A v ≠ 0) (hi : Function.Injective (fderiv ℂ F.A v)) :
    firstJet F v w w ≠ 0 := by
  intro hz
  obtain ⟨_,u,_,hu⟩ := regular_frame (F := F) (x := v)
    (frame.indep.ne_zero (0 : Fin 2)) hr
  let q := fderiv ℂ F.A v w
  let g (x : Vec) := ∑ i, q i * x i
  have hw : pairing F v w = 0 := by rw [← tangentLine_apply]; exact frame.right
  have gv : g v = 0 := by simpa [g,q,hw] using radial_jet F v w
  have gw : g w = 0 := by simpa only [g,q,gauss_deriv_apply,firstJet] using hz
  have hg (a b : ℂ) (x y : Vec) : g (a • x + b • y) = a * g x + b * g y := by
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm]
  have proportional : q = (g u / pairing F v u) • F.A v := by
    have all (x : Vec) : g x = g u / pairing F v u * pairing F v x := by
      let a := -(pairing F v x / pairing F v u)
      have ht : tangentLine F v ((1:ℂ) • x + a • u) = 0 := by
        rw [tangentLine_apply,one_smul,pairing_add,pairing_smul]
        unfold a
        rw [neg_mul,div_mul_cancel₀ _ hu,add_neg_cancel]
      obtain ⟨s,t,he⟩ := frame.span ht
      have h := congrArg g he
      rw [hg,hg,gv,gw,mul_zero,mul_zero,zero_add,one_mul] at h
      rw [eq_neg_of_add_eq_zero_left h.symm]
      unfold a
      ring
    funext j
    simpa [g,pairing,Pi.single_apply] using all (Pi.single j 1)
  let a := (g u / pairing F v u) / ((d+1 : ℕ) : ℂ)
  have he : fderiv ℂ F.A v (a • v) = fderiv ℂ F.A v w := by
    change fderiv ℂ F.A v (a • v) = q
    rw [map_smul,gauss_deriv_radial,smul_smul,proportional]
    unfold a
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
  have h := hi he
  by_cases ha : a = 0
  · exact (frame.indep.ne_zero (1:Fin 2)) (show w = 0 by simpa [ha] using h.symm)
  exact (linearIndependent_fin2.mp frame.indep).2 a⁻¹
    (show a⁻¹ • w = v by rw [← h,inv_smul_smul₀ ha])

/-- The value is regular at *every* preimage. -/
def GaussRegular (F : Form d) (v : Vec) : Prop := F.A v ∉ F.A '' gaussCritical F

theorem GaussRegular.injective (h : GaussRegular F v) :
    Function.Injective (fderiv ℂ F.A v) :=
  by_contra fun hn => h ⟨v,hn,rfl⟩

/-- Rescale a homogeneous representative to attain the same covector
as the center. This keeps the real or complex projective point fixed. -/
theorem same_gauss_lift {x : Vec} (hr : F.A v ≠ 0) (hx : F.A x ≠ 0)
    (he : point (F.A x) = point (F.A v)) :
    ∃ c : ℂ, c ≠ 0 ∧ F.A (c • x) = F.A v := by
  rw [point_eq hx,point_eq hr] at he
  obtain ⟨a,ha,heq⟩ := (mk_eq_iff hx hr).mp he
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.succ_pos d)
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_pow (Nat.succ_ne_zero _)] at hc
    exact ha hc.symm
  exact ⟨c,hn,by rw [F.vector_hom,hc]; exact heq.symm⟩

theorem GaussRegular.injective_at_contact (h : GaussRegular F v) {x : Vec}
    (hr : F.A v ≠ 0) (hx : F.A x ≠ 0) (he : point (F.A x) = point (F.A v)) :
    Function.Injective (fderiv ℂ F.A x) := by
  obtain ⟨c,_,hc⟩ := same_gauss_lift hr hx he
  have hi : Function.Injective (fderiv ℂ F.A (c • x)) := by_contra fun hn => h ⟨_,hn,hc⟩
  intro a b hab
  apply hi
  rw [gauss_deriv_hom,gauss_deriv_hom,hab]

/-- Every contact at a regular point of the exceptional line is simple.
The affine origin in this statement is the contact itself. -/
theorem GaussRegular.simple_contact (h : GaussRegular F v) {x y : Vec}
    (hr : F.A v ≠ 0) (hx : F.A x ≠ 0) (he : point (F.A x) = point (F.A v))
    (frame : LineFrame (tangentLine F x) x y) :
    contact F x y 0 = 0 ∧ deriv (contact F x y) 0 ≠ 0 := by
  constructor
  · simpa [contact,tangentLine_apply] using frame.right
  · simpa [contact_deriv] using simple_of_gauss_injective frame hx
      (h.injective_at_contact hr hx he)

theorem NormalizedCenter.frame (hc : NormalizedCenter F v w u) :
    LineFrame (tangentLine F v) v w ∧ F.A v ≠ 0 ∧ firstJet F v w w ≠ 0 := by
  have hw := hc.tangent
  have hu := hc.regular
  change pairing F (centeredMap v w u ![0,0,1]) w = 0 at hw
  change pairing F (centeredMap v w u ![0,0,1]) u ≠ 0 at hu
  simp [centeredMap_apply] at hw hu
  have h₀ : tangentLine F v ≠ 0 := by
    intro he
    apply hu
    rw [← tangentLine_apply,he]
    rfl
  have hi : LinearIndependent ℂ ![v,w] := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · intro he
      change w = 0 at he
      have h : centeredMap v w u ![1,0,0] = centeredMap v w u 0 := by
        simp [centeredMap_apply,he]
      exact one_ne_zero (α := ℂ) (congrFun (hc.invertible.1 h) 0)
    · intro a he
      change a • w = v at he
      have h : centeredMap v w u ![a,0,0] = centeredMap v w u ![0,0,1] := by
        simp [centeredMap_apply,he]
      exact zero_ne_one (α := ℂ) (congrFun (hc.invertible.1 h) 2)
  refine ⟨⟨h₀,by rw [tangentLine_apply]; exact F.radial _,by rw [tangentLine_apply,hw],hi⟩,?_,?_⟩
  · exact fun hz => hu (by simp [pairing,hz])
  · let f := centerA (centeredForm F v w u).A
    have hf : DifferentiableAt ℂ f 0 := by
      have hr : DifferentiableAt ℂ (fun z : ℂ × ℂ => ![z.1,z.2,(1:ℂ)]) 0 := by
        apply differentiableAt_pi.mpr
        intro j
        match j with
        | 0 => exact differentiableAt_fst
        | 1 => exact differentiableAt_snd
        | 2 => exact differentiableAt_const _
      exact ((centeredForm F v w u).entire 0 _).comp _ hr
    have hd : HasDerivAt (fun z : ℂ => ((z,0) : ℂ × ℂ)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have he : f ∘ (fun z : ℂ => (z,(0:ℂ))) = contact F v w := by
      funext z
      change pairing F (centeredMap v w u ![z,0,1]) w = _
      simp [centeredMap_apply,contact]
    have hh := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl).deriv
    rw [he,contact_deriv,zero_smul,zero_add] at hh
    rw [hh]
    exact hc.simple

/-- Pick the tangent line outside a null subset of the dual cone without
losing an open condition already imposed on the center. -/
theorem center_avoiding_values (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) {U : Set Vec} (ho : IsOpen U) (hd : Dense U)
    {T : Set Vec} (hT : volume T = 0) :
    ∃ v ∈ U, v ≠ 0 ∧ point v ∉ K ∧ F.A v ∉ T ∧ GaussRegular F v ∧
      ∃ w u, NormalizedCenter F v w u := by
  obtain ⟨a,hau,ha,hout,w,u,hc⟩ := normalized_center_in_open h hK hp ho hd
  obtain ⟨hf,hr,hs⟩ := hc.frame
  let D := U ∩ {x : Vec | x ≠ 0 ∧ point x ∉ K ∧ F.A x ≠ 0}
  have hD : D ∈ 𝓝 a :=
    inter_mem (ho.mem_nhds hau) (inter_mem (continuousAt_id.eventually_ne (show id a ≠ 0 from ha))
      (inter_mem ((continuousAt_point ha).preimage_mem_nhds
        (hK.compact.isClosed.isOpen_compl.mem_nhds hout))
        ((F.diff a).continuousAt.eventually_ne hr)))
  have him : F.A '' D ∈ 𝓝 (F.A a) := by
    rw [← gauss_open_of_simple hf hr hs]
    exact image_mem_map hD
  have hex : ∃ v ∈ D, F.A v ∉ T ∪ F.A '' gaussCritical F := by
    by_contra hn
    apply (Measure.measure_pos_of_mem_nhds volume him).ne'
    refine measure_mono_null ?_ (measure_union_null hT (gauss_critical_null F))
    rintro _ ⟨v,hv,rfl⟩
    exact by_contra fun he => hn ⟨v,hv,he⟩
  obtain ⟨v,⟨hv,hv₀,hout',hr'⟩,hn⟩ := hex
  have hreg : GaussRegular F v := fun h' => hn (Or.inr h')
  obtain ⟨y,b,hf',hb⟩ := regular_frame hv₀ hr'
  have hjet := simple_of_gauss_injective hf' hr' hreg.injective
  refine ⟨v,hv,hv₀,hout',fun h' => hn (Or.inl h'),hreg,y,b,normalize_center hv₀ hb ?_ hjet⟩
  rw [← tangentLine_apply]
  exact hf'.right

/-- The conditions of §1 concerning the center, the singularities and
the full exceptional line. The other pencil members may have multiple roots. -/
structure GenericCenter (F : Form d) (K : Set P) (v w u : Vec) : Prop where
  nonzero : v ≠ 0
  outside : point v ∉ K
  normalized : NormalizedCenter F v w u
  regularValue : GaussRegular F v
  tangent_avoids : ∀ p : Vec, p ≠ 0 → F.A p = 0 → pairing F v p ≠ 0
  one_singularity : ∀ (L : Vec →L[ℂ] ℂ), L ≠ 0 → L v = 0 →
    ∀ p q : Vec, p ≠ 0 → q ≠ 0 → F.A p = 0 → F.A q = 0 →
      L p = 0 → L q = 0 → point p = point q

private theorem singular_lift (h : Presents F B) {p : Vec} (hp : p ≠ 0) (hs : F.A p = 0) :
    point p ∈ B.atlas.singular := by
  rw [point_eq hp]
  exact fun hr => (h.regular p hp).mp hr hs

/-- A reduced form has finitely many singularities. We avoid all their
polars and the lines joining all pairs, as well as a prescribed family
of lines and a null exceptional set of conormals. -/
theorem generic_center_avoiding (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) (hred : F.Reduced) {I : Type*} [Finite I]
    (L : I → Vec →L[ℂ] ℂ) (hL : ∀ i, L i ≠ 0) {T : Set Vec} (hT : volume T = 0) :
    ∃ v w u, GenericCenter F K v w u ∧ (∀ i, L i v ≠ 0) ∧ F.A v ∉ T := by
  let S := B.atlas.singular
  letI : Finite S := (h.finite_singular hred).to_subtype
  let x : S → Vec := fun p => liftP p
  choose M hM using fun j : S × S => equation_through_pair (x j.1) (x j.2)
  obtain ⟨q,hq⟩ := hK.nonempty
  obtain ⟨a,ha,rfl⟩ := mk_surjective q
  obtain ⟨ho,hd⟩ := avoid_lines L hL
  obtain ⟨ho',hd'⟩ := avoid_lines M (fun j => (hM j).1)
  obtain ⟨ho'',hd''⟩ := avoid_polars (no_invariant_line h hK) ha
    ((h.regular a ha).mp (hK.regular hq)) x (fun p => liftP_ne p)
  obtain ⟨v,⟨hl,hm,ht⟩,hv,hout,hval,hreg,w,u,hc⟩ :=
    center_avoiding_values h hK hp (ho.inter (ho'.inter ho''))
      (hd.inter_of_isOpen_left (hd'.inter_of_isOpen_left hd'' ho') ho) hT
  refine ⟨v,w,u,⟨hv,hout,hc,hreg,?_,?_⟩,hl,hval⟩
  · intro p hp' hs hz
    let i : S := ⟨point p,singular_lift h hp' hs⟩
    obtain ⟨c,_,he⟩ := liftP_smul hp'
    apply ht i
    change pairing F v (liftP (point p)) = 0
    rw [he,pairing_smul,hz,mul_zero]
  · intro A hn he p r hp' hr' hs₁ hs₂ ha₁ ha₂
    by_contra hne
    let i : S := ⟨point p,singular_lift h hp' hs₁⟩
    let j : S := ⟨point r,singular_lift h hr' hs₂⟩
    obtain ⟨c,_,hc'⟩ := liftP_smul hp'
    obtain ⟨e,_,he'⟩ := liftP_smul hr'
    have hf : LineFrame A (x i) (x j) := by
      refine ⟨hn,?_,?_,linearIndependent_fin2.mpr ⟨liftP_ne j,?_⟩⟩
      · change A (liftP (point p)) = 0
        rw [hc',map_smul,ha₁,smul_zero]
      · change A (liftP (point r)) = 0
        rw [he',map_smul,ha₂,smul_zero]
      · intro b hb
        change b • liftP (point r) = liftP (point p) at hb
        have hb' : b ≠ 0 := by
          intro hz
          exact liftP_ne (point p) (by rw [← hb,hz,zero_smul])
        exact hne (by simpa [point_smul (liftP_ne _) hb'] using (congrArg point hb).symm)
    obtain ⟨a,b,hab⟩ := hf.span he
    apply hm (i,j)
    rw [← hab,map_add,map_smul,map_smul,(hM (i,j)).2.1,(hM (i,j)).2.2,smul_zero,smul_zero,
      add_zero]

theorem generic_center (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) (hred : F.Reduced) :
    ∃ v w u, GenericCenter F K v w u := by
  obtain ⟨v,w,u,hc,_⟩ := generic_center_avoiding h hK hp hred (fun _ : Empty => 0)
    (fun i => nomatch i) (measure_empty : volume (∅ : Set Vec) = 0)
  exact ⟨v,w,u,hc⟩

/-- The line `G(v)` is transverse to the regular saturated set when no
conormal direction along it equals `[F.A v]`. -/
def TangentTransverse (F : Form d) (K : Set P) (v : Vec) : Prop :=
  ∀ x ∈ cone K, point (F.A x) ≠ point (F.A v)

theorem generic_center_transverse_of_null (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hp : K ≠ univ) (hred : F.Reduced) (hnull : volume (cone K) = 0)
    {I : Type*} [Finite I] (L : I → Vec →L[ℂ] ℂ) (hL : ∀ i, L i ≠ 0) :
    ∃ v w u, GenericCenter F K v w u ∧ (∀ i, L i v ≠ 0) ∧ TangentTransverse F K v := by
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (F.diff.restrictScalars ℝ).differentiableOn hnull
  obtain ⟨v,w,u,hc,hl,ht⟩ := generic_center_avoiding h hK hp hred L hL hn
  refine ⟨v,w,u,hc,hl,?_⟩
  rintro x ⟨hx,hx'⟩ he
  obtain ⟨c,hc',hcx⟩ := same_gauss_lift hc.normalized.frame.2.1
    ((h.regular x hx).mp (hK.regular hx')) he
  apply ht
  refine ⟨_,⟨smul_ne_zero hc' hx,?_⟩,hcx⟩
  rw [← point_eq (smul_ne_zero hc' hx),point_smul hx hc',point_eq hx]
  exact hx'

/-- In the centered coordinates a finite point of the exceptional fiber
is `[w + z v]`. Its vertical coefficient is the original pairing with `v`. -/
theorem centered_finite_coefficient (F : Form d) (v w u : Vec) (V : ℂ × ℂ → ℝ) :
    (finiteFamily (centeredForm F v w u) V).p 0 = contact F w v := by
  funext z
  change pairing F (centeredMap v w u ![1,0,z]) v = _
  simp [centeredMap_apply,contact,add_comm]

theorem GenericCenter.finite_direction (hc : GenericCenter F K v w u)
    {z : ℂ} (hz : contact F w v z = 0) :
    F.A (z • v + w) ≠ 0 ∧ point (F.A (z • v + w)) = point (F.A v) ∧
      LineFrame (tangentLine F (z • v + w)) (z • v + w) v := by
  let x := z • v + w
  have hi := hc.normalized.invertible
  have hvw : pairing F v w = 0 := by
    rw [← tangentLine_apply]
    exact hc.normalized.frame.1.right
  have hvu : pairing F v u ≠ 0 := by
    have he := hc.normalized.regular
    change pairing F (centeredMap v w u ![0,0,1]) u ≠ 0 at he
    simpa [centeredMap_apply] using he
  have hvv : pairing F v v = 0 := F.radial v
  have hxv : pairing F x v = 0 := hz
  have hxw : pairing F x w = 0 := by
    have h : pairing F x (z • v + w) = 0 := F.radial _
    simpa [pairing_add,pairing_smul,hxv] using h
  have hne (c : ℂ) : c • v ≠ x := by
    intro he
    have h : centeredMap v w u ![0,0,c] = centeredMap v w u ![1,0,z] := by
      simpa [centeredMap_apply,add_comm,x] using he
    exact zero_ne_one (α := ℂ) (congrFun (hi.1 h) 0)
  have hx : x ≠ 0 := by simpa using (hne 0).symm
  have hr : F.A x ≠ 0 := by
    intro hr
    apply hc.tangent_avoids x hx hr
    simp [x,pairing_add,pairing_smul,hvv,hvw]
  let c := pairing F x u / pairing F v u
  have he (t : Vec) : pairing F x t = c * pairing F v t := by
    obtain ⟨s,rfl⟩ := hi.2 t
    simp only [centeredMap_apply,pairing_add,pairing_smul,hxv,hxw,hvw,hvv,mul_zero,
      zero_add,add_zero]
    unfold c
    field_simp
    ring
  have heq : F.A x = c • F.A v := by
    funext j
    simpa [pairing,Pi.single_apply] using he (Pi.single j 1)
  have hcn : c ≠ 0 := fun h => hr (by rw [heq,h,zero_smul])
  obtain ⟨_,_,frame,_⟩ := regular_frame hx hr
  refine ⟨hr,?_,frame.ne,frame.left,?_,linearIndependent_fin2.mpr ⟨hc.nonzero,hne⟩⟩
  · change point (F.A x) = _
    rw [heq,point_smul hc.normalized.frame.2.1 hcn]
  · rw [tangentLine_apply]
    exact hxv

/-- All the other roots on the exceptional line are simple by regularity
of the Gauss value and exclusion of singular points on that line. -/
theorem GenericCenter.finite_simple (hc : GenericCenter F K v w u) (V : ℂ × ℂ → ℝ) :
    ∀ z, (finiteFamily (centeredForm F v w u) V).p 0 z = 0 →
      deriv ((finiteFamily (centeredForm F v w u) V).p 0) z ≠ 0 := by
  rw [centered_finite_coefficient]
  intro z hz
  obtain ⟨hr,he,hf⟩ := hc.finite_direction hz
  rw [contact_deriv]
  exact simple_of_gauss_injective hf hr
    (hc.regularValue.injective_at_contact hc.normalized.frame.2.1 hr he)

theorem GenericCenter.count (hc : GenericCenter F K v w u) (V : ℂ × ℂ → ℝ) :
    ∃ s : Finset ℂ, s.card + 1 = d ∧
      ∀ z, z ∈ s ↔ (finiteFamily (centeredForm F v w u) V).p 0 z = 0 :=
  hc.normalized.atCenter.exact_finite_roots V (hc.finite_simple V)

/-! ## The real hypersurface in the dual incidence argument -/

/-- The point in the smooth patch depends on three real variables.
A further complex scalar parametrizes its lifts to the affine cone.
We deliberately leave the imaginary part of the second argument unused. -/
private def patchPoint (z : Vec) : ℂ × ℝ × ℝ := (z 0,(z 1).re,0)

private def patchCone {p : P} (S : SmoothPatch K p) (i : Fin 3) (z : Vec) : Vec :=
  z 2 • rep i (chart i (S.e (patchPoint z)))

private def patchDomain {p : P} (S : SmoothPatch K p) (i : Fin 3) : Set Vec :=
  {z | patchPoint z ∈ S.e.source ∧ S.e (patchPoint z) ∈ (chart i).source}

private theorem patchCone_diff {p : P} (S : SmoothPatch K p) (i : Fin 3) {z : Vec}
    (hz : z ∈ patchDomain S i) : DifferentiableAt ℝ (patchCone S i) z := by
  have h (j : Fin 3) : DifferentiableAt ℝ (fun t : Vec => t j) z := differentiableAt_apply _ _
  have hd : DifferentiableAt ℝ patchPoint z :=
    (h 0).prodMk ((Complex.reCLM.differentiableAt.comp z (h 1)).prodMk (differentiableAt_const _))
  have he := ((S.smooth _ hz.1 i hz.2).1.differentiableAt (by simp)).comp z hd
  exact (h 2).smul (((rep_analytic i _).differentiableAt.restrictScalars ℝ).comp z he)

private theorem patchCone_null {p : P} (S : SmoothPatch K p) (i : Fin 3) :
    volume (patchCone S i '' patchDomain S i) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fderiv ℝ (patchCone S i))
    (fun z hz => (patchCone_diff S i hz).hasFDerivAt.hasFDerivWithinAt)
  intro z hz
  let e : Vec := ![0,Complex.I,0]
  have he : e ≠ 0 := nonzero_of_coord (i := 1) Complex.I_ne_zero
  have hγ : HasDerivAt (fun t : ℝ => t • e + z) e 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).add_const z
  have hc : (patchCone S i ∘ (fun t : ℝ => t • e + z)) =ᶠ[𝓝 0] fun _ => patchCone S i z := by
    apply Eventually.of_forall
    intro t
    have hx : patchPoint (t • e + z) = patchPoint z := by
      simp [patchPoint,e,Complex.real_smul]
    rw [Function.comp_apply,patchCone,hx,patchCone]
    simp [e]
  have h₀ := ((patchCone_diff S i hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
    (by simp)).unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq hc)
  by_contra hn
  apply he
  apply ((fderiv ℝ (patchCone S i) z).toLinearMap.equivOfDetNeZero hn).injective
  exact h₀.trans (map_zero _).symm

private theorem patchCone_covers {p : P} (S : SmoothPatch K p) (i : Fin 3)
    {x : Vec} (hx : x ≠ 0) (hk : mk x hx ∈ K) (hs : mk x hx ∈ S.e.target)
    (hi : mk x hx ∈ (chart i).source) : x ∈ patchCone S i '' patchDomain S i := by
  let a := S.e.symm (mk x hx)
  have ha : a ∈ S.e.source := S.e.map_target hs
  have he : S.e a = mk x hx := S.e.right_inv hs
  have h₀ : a.2.2 = 0 := (S.flat a ha).mp (he.symm ▸ hk)
  let y := chart i (mk x hx)
  have hy : mk (rep i y) (rep_ne i y) = mk x hx := (chart i).left_inv hi
  obtain ⟨c,_,hc⟩ := (mk_eq_iff (rep_ne i y) hx).mp hy
  let z : Vec := ![a.1,(a.2.1:ℂ),c]
  have hz : patchPoint z = a := by
    apply Prod.ext
    · rfl
    · exact Prod.ext (Complex.ofReal_re _) h₀.symm
  refine ⟨z,⟨hz.symm ▸ ha,by rw [hz,he]; exact hi⟩,?_⟩
  rw [patchCone,hz,he]
  exact hc.symm

/-- A smooth Levi-flat hypersurface lifts to a set of zero six-dimensional
measure, by finite local parametrizations of rank at most five. -/
theorem smooth_cone_null (hs : SmoothLeviFlat K) : volume (cone K) = 0 := by
  let S : ∀ p : K, SmoothPatch K p.val := fun p => (hs.patches p p.property).some
  obtain ⟨s,hcover⟩ := hs.compact.elim_finite_subcover
    (fun p => (S p).e.target) (fun p => (S p).e.open_target) (by
      intro p hp
      let P₀ := S ⟨p,hp⟩
      exact mem_iUnion.mpr ⟨⟨p,hp⟩, show p ∈ P₀.e.target by
        exact (congrArg (fun q => q ∈ P₀.e.target) P₀.center).mp (P₀.e.map_source P₀.src)⟩)
  let Y (p : ↥s) (i : Fin 3) := patchCone (S p) i '' patchDomain (S p) i
  have hn : volume (⋃ p, ⋃ i, Y p i) = 0 :=
    measure_iUnion_null fun p => measure_iUnion_null fun i => patchCone_null (S p) i
  apply measure_mono_null _ hn
  rintro x ⟨hx,hk⟩
  obtain ⟨p,hp,ht⟩ := mem_iUnion₂.mp (hcover hk)
  obtain ⟨i,hi⟩ := chart_cover (mk x hx)
  exact mem_iUnion₂.mpr ⟨⟨p,hp⟩,i,patchCone_covers (S p) i hx hk ht hi⟩

/-- The distinguished line has no tangencies to the given hypersurface.
The statement concerns the exceptional line only. -/
theorem generic_center_transverse (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hred : F.Reduced) (hs : SmoothLeviFlat K)
    {I : Type*} [Finite I] (L : I → Vec →L[ℂ] ℂ) (hL : ∀ i, L i ≠ 0) :
    ∃ v w u, GenericCenter F K v w u ∧ (∀ i, L i v ≠ 0) ∧ TangentTransverse F K v := by
  have hn := smooth_cone_null hs
  have hp : K ≠ univ := by
    intro he
    have hm : cone K ∈ 𝓝 (1:Vec) := by
      filter_upwards [continuousAt_id.eventually_ne (show id (1:Vec) ≠ 0 from one_ne_zero)]
        with z hz
      exact ⟨hz,by rw [he]; trivial⟩
    exact (Measure.measure_pos_of_mem_nhds volume hm).ne' hn
  exact generic_center_transverse_of_null h hK hp hred hn L hL

/-- No finite contact on the distinguished line lies in the real cut. -/
theorem GenericCenter.avoids_finite (hc : GenericCenter F K v w u)
    (ht : TangentTransverse F K v) (z : ℂ) :
    point (centeredMap v w u ![1,0,z]) ∈ K → (centeredForm F v w u).A ![1,0,z] 2 ≠ 0 := by
  intro hk hz
  change pairing F (centeredMap v w u ![1,0,z]) v = 0 at hz
  have he : centeredMap v w u ![1,0,z] = z • v + w := by simp [centeredMap_apply,add_comm]
  rw [he] at hk hz
  obtain ⟨_,hdir,hf⟩ := hc.finite_direction (z := z) hz
  have hx : z • v + w ≠ 0 := hf.indep.ne_zero (0 : Fin 2)
  exact ht _ ⟨hx,by rwa [← point_eq hx]⟩ hdir

/-- The geometric center used for the exceptional fiber, with no further
prescribed lines. -/
theorem smooth_generic_center (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hred : F.Reduced) (hs : SmoothLeviFlat K) :
    ∃ v w u, GenericCenter F K v w u ∧ TangentTransverse F K v := by
  obtain ⟨v,w,u,hc,_,ht⟩ := generic_center_transverse h hK hred hs
    (fun _ : Empty => 0) (fun i => nomatch i)
  exact ⟨v,w,u,hc,ht⟩

/-- Tangency along holomorphic plaque germs and regularity on the
hypersurface suffice for the saturated-set input to the center choice. -/
theorem tangent_generic_center (h : Presents F B) (hred : F.Reduced) (hs : SmoothLeviFlat K)
    (hr : ∀ v (hv : v ≠ 0), mk v hv ∈ K → F.A v ≠ 0) (ht : F.Tangent K) :
    ∃ v w u, GenericCenter F K v w u ∧ TangentTransverse F K v :=
  smooth_generic_center h (h.smooth_regular_compact hs hr ht) hred hs

end Levi.ConePencil
