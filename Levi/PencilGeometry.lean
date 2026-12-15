import Levi.PencilResidue
import Levi.NoEquation
import Levi.Darboux
import Levi.ProjectiveClosure
import Mathlib.Algebra.Polynomial.Roots

/-!
# Tangency divisors on projective lines

Section 1 of the pencil argument. For a degree-`d` form, contraction with
the direction of a projective line is a polynomial of degree at most `d`
on the affine chart. The radial identity removes the apparent top term.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Module Submodule Asymptotics

variable {d : ℕ} {F : Form d} {x y : Vec} {L : Vec →L[ℂ] ℂ}

/-- Evaluate the form on a fixed direction. -/
def pairing (F : Form d) (v w : Vec) : ℂ := ∑ i, F.A v i * w i

/-- On a line parametrized by `z ↦ [x + z y]`, the contracted form. -/
def contact (F : Form d) (x y : Vec) (z : ℂ) : ℂ := pairing F (z • y + x) y

theorem pairing_diff (F : Form d) (w : Vec) :
    Differentiable ℂ (fun v => pairing F v w) :=
  Differentiable.sum fun i _ => (F.entire i).mul_const _

theorem pairing_hom (F : Form d) (c : ℂ) (v w : Vec) :
    pairing F (c • v) w = c ^ (d+1) * pairing F v w := by
  simp only [pairing,F.hom,Finset.mul_sum,mul_assoc]

theorem contact_diff (F : Form d) (x y : Vec) : Differentiable ℂ (contact F x y) :=
  (pairing_diff F y).comp ((differentiable_id.smul_const y).add_const x)

/-- The order-`d+1` growth coefficient is the radial contraction at infinity. -/
theorem contact_growth (F : Form d) (x y : Vec) :
    Tendsto (fun z : ℂ => z⁻¹ ^ (d+1) * contact F x y z) (cocompact ℂ) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have ht : Tendsto (fun z : ℂ => y + z⁻¹ • x) (cocompact ℂ) (𝓝 y) := by
    simpa using (hi.smul (tendsto_const_nhds (x := x))).const_add y
  have hv := (pairing_diff F y).continuous.continuousAt.tendsto.comp ht
  rw [show pairing F y y = 0 from F.radial y] at hv
  refine Tendsto.congr' ?_ hv
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  have h : z⁻¹ • (z • y + x) = y + z⁻¹ • x := by
    rw [smul_add,inv_smul_smul₀ (show z ≠ 0 from hz)]
  dsimp only [Function.comp_apply,contact]
  rw [← h,pairing_hom]

open Polynomial in
private theorem polynomial_of_growth (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ht : Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * f z) (cocompact ℂ) (𝓝 0)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, p.eval z = f z := by
  induction n generalizing f with
  | _ =>
    have hg : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
    have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have he (k : ℕ) (hk : Tendsto (fun z : ℂ => z⁻¹ ^ (k+1) * f z) (cocompact ℂ) (𝓝 0)) :
        Tendsto (fun z : ℂ => z⁻¹ ^ k * dslope f 0 z) (cocompact ℂ) (𝓝 0) := by
      have h₀ := hk.sub ((hi.pow (k+1)).mul_const (f 0))
      simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero] at h₀
      refine Tendsto.congr' ?_ h₀
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      rw [dslope_of_ne _ (show z ≠ 0 from hz),slope_def_field,sub_zero,div_eq_mul_inv,pow_succ]
      ring
    have hid (z : ℂ) : z * dslope f 0 z + f 0 = f z := by
      simpa using congrArg (fun a => a + f 0) (sub_smul_dslope f 0 z)
    first
    | exact ⟨C (f 0),by simp,fun z => by
        have hz := hg.apply_eq_of_tendsto_cocompact z (by simpa using he 0 ht)
        simpa [hz] using hid z⟩
    | rename_i n ih
      obtain ⟨p,hp,h⟩ := ih _ hg (he (n+1) ht)
      refine ⟨X * p + C (f 0),natDegree_add_le_of_degree_le ?_ ?_,?_⟩
      · exact (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
      · simp
      · intro z
        simpa [h] using hid z

/-- The affine restriction of the twisted one-form has degree at most `d`. -/
theorem contact_polynomial (F : Form d) (x y : Vec) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, p.eval z = contact F x y z :=
  polynomial_of_growth d _ (contact_diff F x y) (contact_growth F x y)

/-- Homogeneous coordinates on `ker L`, with `y` the point at infinity. -/
structure LineFrame (L : Vec →L[ℂ] ℂ) (x y : Vec) : Prop where
  ne : L ≠ 0
  left : L x = 0
  right : L y = 0
  indep : LinearIndependent ℂ ![x,y]

theorem lineFrame_exists (hL : L ≠ 0) : ∃ x y, LineFrame L x y := by
  obtain ⟨x,y,hx,hy,hny,h⟩ := Levi.LineZero.line_vectors L
  refine ⟨x,y,hL,hx,hy,linearIndependent_fin2.mpr ⟨hny,?_⟩⟩
  intro a he
  change a • y = x at he
  apply h (-a)
  rw [neg_smul,he,neg_add_cancel]

theorem LineFrame.span (h : LineFrame L x y) {v : Vec} (hv : L v = 0) :
    ∃ a b : ℂ, a • x + b • y = v := by
  let T := L.toLinearMap
  have hn : T ≠ 0 := fun h₀ => h.ne (ContinuousLinearMap.ext fun u => LinearMap.congr_fun h₀ u)
  have hs : Submodule.span ℂ {x,y} ≤ LinearMap.ker T := by
    rw [span_le,pair_subset_iff]
    exact ⟨LinearMap.mem_ker.mpr h.left,LinearMap.mem_ker.mpr h.right⟩
  have heq : Submodule.span ℂ {x,y} = LinearMap.ker T := by
    apply eq_of_le_of_finrank_le hs
    have hlt := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hn)
    have hdim := finrank_span_eq_card h.indep
    rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at hdim
    rw [hdim]
    change finrank ℂ (LinearMap.ker T) < finrank ℂ (Fin 3 → ℂ) at hlt
    rw [finrank_pi,Fintype.card_fin] at hlt
    exact Nat.le_of_lt_succ hlt
  rw [← mem_span_pair,heq,LinearMap.mem_ker]
  exact hv

theorem pairing_add (F : Form d) (v x y : Vec) :
    pairing F v (x+y) = pairing F v x + pairing F v y := by
  simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem pairing_smul (F : Form d) (v x : Vec) (c : ℂ) :
    pairing F v (c • x) = c * pairing F v x := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

/-- On the overlap the two expressions differ by the transition of a
degree-`d` bundle and the minus sign of coordinate inversion. -/
theorem contact_transition (F : Form d) (x y : Vec) {z : ℂ} (hz : z ≠ 0) :
    contact F x y z = -z^d * contact F y x z⁻¹ := by
  have h : pairing F (z • y + x) (z • y + x) = 0 := F.radial _
  rw [pairing_add,pairing_smul] at h
  have h' : pairing F (z • y + x) x = z ^ (d+1) * contact F y x z⁻¹ := by
    rw [contact,← pairing_hom,smul_add,smul_inv_smul₀ hz,add_comm]
  rw [h'] at h
  apply mul_left_cancel₀ hz
  change z * pairing F (z • y + x) y = _
  rw [eq_neg_of_add_eq_zero_left h,pow_succ]
  ring

private theorem contact_zero_swap (hf : ∀ z, contact F x y z = 0) :
    ∀ z, contact F y x z = 0 := by
  have he (z : ℂ) (hz : z ≠ 0) : contact F y x z = 0 := by
    rw [contact_transition F y x hz,hf,mul_zero]
  exact fun z => closure_minimal (s := {(0:ℂ)}ᶜ) (fun a ha => he a ha)
    (isClosed_eq (contact_diff F y x).continuous continuous_const)
    ((dense_compl_singleton (0:ℂ)) z)

/-- If the restriction vanishes identically, the line is invariant in
the sense of the projective foliation model, including singular points. -/
theorem LineFrame.invariant (h : LineFrame L x y) (hf : ∀ z, contact F x y z = 0) :
    F.Invariant L := by
  have annihilate (v : Vec) (hv : L v = 0) : pairing F v x = 0 ∧ pairing F v y = 0 := by
    obtain ⟨a,b,rfl⟩ := h.span hv
    by_cases ha : a = 0
    · have hx : pairing F y x = 0 := by simpa [contact] using contact_zero_swap hf 0
      have hy : pairing F y y = 0 := F.radial _
      simp [ha,pairing_hom,hx,hy]
    have hy : pairing F (a • x + b • y) y = 0 := by
      rw [show a • x + b • y = a • ((b/a) • y + x) by
        rw [smul_add,smul_smul,mul_div_cancel₀ _ ha,add_comm],pairing_hom]
      exact mul_eq_zero_of_right _ (hf _)
    have hr : pairing F (a • x + b • y) (a • x + b • y) = 0 := F.radial _
    rw [pairing_add,pairing_smul,pairing_smul,hy,mul_zero,add_zero] at hr
    exact ⟨(mul_eq_zero.mp hr).resolve_left ha,hy⟩
  obtain ⟨u,hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra hn
    exact h.ne (ContinuousLinearMap.ext fun u => by_contra fun h' => hn ⟨u,h'⟩)
  refine ⟨h.ne,?_⟩
  intro v _ hv
  obtain ⟨hx,hy⟩ := annihilate v hv
  refine ⟨pairing F v u / L u,?_⟩
  intro w
  obtain ⟨a,b,he⟩ := h.span (show L (w + (-(L w / L u)) • u) = 0 by
    rw [map_add,map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ hu,add_neg_cancel])
  have hz := congrArg (pairing F v) he
  simp only [pairing_add,pairing_smul,hx,hy,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at hz
  change pairing F v w = _
  rw [(sub_eq_zero.mp hz.symm)]
  ring

/-- Finite affine zeros counted by a multiset, including multiplicities. -/
theorem LineFrame.contact_roots (h : LineFrame L x y) (hn : ¬ F.Invariant L) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ d ∧
      (∀ z, p.eval z = contact F x y z) ∧ p.roots.card ≤ d ∧
      ∀ z, z ∈ p.roots ↔ contact F x y z = 0 := by
  obtain ⟨p,hdeg,he⟩ := contact_polynomial F x y
  have hp : p ≠ 0 := by
    intro h₀
    exact hn (h.invariant fun z => by rw [← he,h₀,Polynomial.eval_zero])
  refine ⟨p,hp,hdeg,he,(Polynomial.card_roots' p).trans hdeg,fun z => ?_⟩
  rw [Polynomial.mem_roots hp,Polynomial.IsRoot,he]

/-- Finite tangencies on the two affine charts of any noninvariant line. -/
theorem LineFrame.finite_contacts (h : LineFrame L x y) (hn : ¬ F.Invariant L) :
    {z | contact F x y z = 0}.Finite ∧ {z | contact F y x z = 0}.Finite := by
  have aux {v w : Vec} (hv : ¬ ∀ z, contact F v w z = 0) :
      {z | contact F v w z = 0}.Finite := by
    obtain ⟨p,_,he⟩ := contact_polynomial F v w
    have hp : p ≠ 0 := by
      intro h₀
      exact hv fun z => by rw [← he,h₀,Polynomial.eval_zero]
    exact (Polynomial.finite_setOf_isRoot hp).subset fun z hz => (he z).trans hz
  exact ⟨aux fun h₀ => hn (h.invariant h₀),aux fun h₀ => hn (h.invariant (contact_zero_swap h₀))⟩

/-- This uses just intersection with a line and saturation along it. -/
theorem no_invariant_line {ι : Type*} {B : Levi.FlowBox.Boxes P ι} {K : Set P}
    (h : Presents F B) (hK : B.atlas.RegularCompact K) (L : Vec →L[ℂ] ℂ) :
    ¬ F.Invariant L := by
  intro hi
  obtain ⟨_,hv,hp,hl⟩ := (h.discs hK).meets_line hK.nonempty hK.compact L
  exact h.avoids_line hK hi hv hp hl

/-- The first derivative of the coefficients, applied to a base direction
`w` and paired with `u`. -/
def firstJet (F : Form d) (v w u : Vec) : ℂ :=
  ∑ i, fderiv ℂ (fun q => F.A q i) v w * u i

theorem firstJet_continuous (F : Form d) (w u : Vec) :
    Continuous (fun q => firstJet F q w u) := by
  apply continuous_finset_sum
  intro i _
  have h : Continuous (fun q => fderiv ℂ (fun r => F.A r i) q w) :=
    (ContinuousLinearMap.apply ℂ ℂ w).continuous.comp
      (continuous_iff_continuousAt.mpr fun q => (F.analytic i q).fderiv.continuousAt)
  exact h.mul continuous_const

theorem firstJet_direction (F : Form d) (v y u : Vec) (a : ℂ) :
    firstJet F v (y + a • u) (y + a • u) =
      firstJet F v y y + a * (firstJet F v y u + firstJet F v u y + a * firstJet F v u u) := by
  simp only [firstJet,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contact_deriv (F : Form d) (x y : Vec) (z : ℂ) :
    deriv (contact F x y) z = firstJet F (z • y + x) y y := by
  have hd : HasDerivAt (fun t : ℂ => t • y + x) y z := by
    simpa using ((hasDerivAt_id' z).smul_const y).add_const x
  exact (HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (((F.entire i _).hasFDerivAt.comp_hasDerivAt z hd).mul_const (y i))).deriv

/-- If all nearby regular tangencies are inflections, the tangent line
itself is invariant. A first-order scalar ODE suffices. -/
theorem invariant_of_inflections (frame : LineFrame L x y)
    (ht : pairing F x y = 0) {u : Vec} (hu : pairing F x u ≠ 0)
    (hall : ∀ᶠ v in 𝓝 x, ∀ w : Vec, pairing F v w = 0 → firstJet F v w w = 0) :
    F.Invariant L := by
  let v (z : ℂ) := z • y + x
  let g (z : ℂ) := pairing F (v z) u
  let f := contact F x y
  let a (z : ℂ) := -(f z / g z)
  let k (z : ℂ) := (firstJet F (v z) y u + firstJet F (v z) u y +
    a z * firstJet F (v z) u u) / g z
  have hv : ContinuousAt v 0 := (continuousAt_id.smul continuousAt_const).add continuousAt_const
  have hv₀ : v 0 = x := by simp [v]
  have hg : ContinuousAt g 0 := (pairing_diff F u).continuous.continuousAt.comp hv
  have hg₀ : g 0 ≠ 0 := by simpa [g,hv₀] using hu
  have ha : ContinuousAt a 0 := (((contact_diff F x y 0).continuousAt.div hg hg₀)).neg
  have hjet (r s : Vec) : ContinuousAt (fun z => firstJet F (v z) r s) 0 :=
    (firstJet_continuous F r s).continuousAt.comp hv
  have hk : ContinuousAt k 0 :=
    (((hjet y u).add (hjet u y)).add (ha.mul (hjet u u))).div hg hg₀
  have he : deriv f =ᶠ[𝓝 0] fun z => k z * f z := by
    filter_upwards [hg.eventually_ne hg₀,hv.eventually (show ∀ᶠ q in 𝓝 (v 0),
      ∀ w : Vec, pairing F q w = 0 → firstJet F q w w = 0 by rw [hv₀]; exact hall)]
      with z hz h
    have tangent : pairing F (v z) (y + a z • u) = 0 := by
      rw [pairing_add,pairing_smul]
      change f z + -(f z / g z) * g z = 0
      rw [neg_mul,div_mul_cancel₀ _ hz,add_neg_cancel]
    have hj := h _ tangent
    rw [firstJet_direction] at hj
    change deriv (contact F x y) z = _
    rw [contact_deriv,show z • y + x = v z from rfl,eq_neg_of_add_eq_zero_left hj]
    unfold k
    rw [show a z = -(f z / g z) from rfl]
    ring
  have hbound : deriv f =O[𝓝 0] f := by
    have hb : (fun z => k z * f z) =O[𝓝 0] f := by
      simpa only [smul_eq_mul,one_mul] using
        (hk.tendsto.isBigO_one ℂ).smul (isBigO_refl f (𝓝 0))
    exact he.trans_isBigO hb
  have h₀ : f 0 = 0 := by simpa [f,contact] using ht
  have hzero := Darboux.zero_of_deriv_bigO h₀ (Eventually.of_forall (contact_diff F x y)) hbound
  have hhol : AnalyticOnNhd ℂ f univ := fun z _ => (contact_diff F x y).analyticAt z
  have heq : f = fun _ => 0 := hhol.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hzero
  exact frame.invariant fun z => congrFun heq z

theorem lineFrame_at (hL : L ≠ 0) (hx : x ≠ 0) (h : L x = 0) :
    ∃ y, LineFrame L x y := by
  let T := L.toLinearMap
  have hd : 1 < finrank ℂ (LinearMap.ker T) := by
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range T).finrank_le
    rw [finrank_self] at h₂
    rw [finrank_pi,Fintype.card_fin] at h₁
    omega
  let v : LinearMap.ker T := ⟨x,h⟩
  have hv : v ≠ 0 := fun he => hx (congrArg Subtype.val he)
  obtain ⟨u,hu⟩ := exists_linearIndependent_pair_of_one_lt_finrank hd hv
  have hi := (hu.map' _ (LinearMap.ker T).ker_subtype)
  refine ⟨u,hL,h,u.property,linearIndependent_fin2.mpr ?_⟩
  exact ⟨(linearIndependent_fin2.mp hi).1,(linearIndependent_fin2.mp hi).2⟩

/-- The tangent line is cut out by the conormal itself. -/
def tangentLine (F : Form d) (x : Vec) : Vec →L[ℂ] ℂ :=
  ∑ j, F.A x j • (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ)

theorem tangentLine_apply (F : Form d) (x w : Vec) : tangentLine F x w = pairing F x w := by
  simp [tangentLine,ContinuousLinearMap.sum_apply,pairing]

theorem regular_frame (hx : x ≠ 0) (hr : F.A x ≠ 0) :
    ∃ y u, LineFrame (tangentLine F x) x y ∧ pairing F x u ≠ 0 := by
  obtain ⟨i,hi⟩ := nonzero_coord hr
  have hu : pairing F x (Pi.single i 1) ≠ 0 := by
    simpa [pairing,Pi.single_apply] using hi
  have hl : tangentLine F x ≠ 0 := by
    intro h
    apply hu
    rw [← tangentLine_apply,h]
    rfl
  obtain ⟨y,hy⟩ := lineFrame_at hl hx (by rw [tangentLine_apply]; exact F.radial _)
  exact ⟨y,_,hy,hu⟩

/-- A simple contact can be found in every neighborhood of a regular point,
assuming no line is invariant. We keep the transverse direction `u` as well
as the tangent direction `w`, so these can serve as affine axes at `v`. -/
theorem noninflection_near (hn : ∀ L, ¬ F.Invariant L) (hx : x ≠ 0) (hr : F.A x ≠ 0)
    {U : Set Vec} (hU : U ∈ 𝓝 x) :
    ∃ v ∈ U, ∃ w u : Vec, v ≠ 0 ∧ pairing F v u ≠ 0 ∧
      pairing F v w = 0 ∧ firstJet F v w w ≠ 0 := by
  obtain ⟨y,u,frame,hu⟩ := regular_frame hx hr
  have ht : pairing F x y = 0 := by rw [← tangentLine_apply]; exact frame.right
  by_contra h
  apply hn _ (invariant_of_inflections frame ht hu ?_)
  filter_upwards [hU,continuousAt_id.eventually_ne (show id x ≠ 0 from hx),
    (pairing_diff F u x).continuousAt.eventually_ne hu] with v hv hv₀ hu' w hw
  by_contra hne
  exact h ⟨v,hv,w,u,hv₀,hu',hw,hne⟩


/-! ## Centered homogeneous coordinates -/

/-- Send `[0:0:1]` to `[v]`, with affine axes `w` and `u`. -/
def centeredMap (v w u : Vec) : Vec →L[ℂ] Vec :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).smulRight w +
    (ContinuousLinearMap.proj 1).smulRight u + (ContinuousLinearMap.proj 2).smulRight v

theorem centeredMap_apply (v w u t : Vec) :
    centeredMap v w u t = t 0 • w + t 1 • u + t 2 • v := rfl

/-- Pull back the original form in the chosen homogeneous coordinates. -/
def centeredForm (F : Form d) (v w u : Vec) : Form d where
  A t j := pairing F (centeredMap v w u t) (![w,u,v] j)
  entire j := (pairing_diff F _).comp (centeredMap v w u).differentiable
  hom c t j := by rw [map_smul,pairing_hom]
  radial t := by
    have h : pairing F (centeredMap v w u t) (centeredMap v w u t) = 0 := F.radial _
    conv at h => lhs; arg 3; rw [centeredMap_apply]
    rw [pairing_add,pairing_add,pairing_smul,pairing_smul,pairing_smul] at h
    rw [Fin.sum_univ_three,mul_comm _ (t 0),mul_comm _ (t 1),mul_comm _ (t 2)]
    exact h

/-- These are the algebraic conditions on the center in (12). -/
structure NormalizedCenter (F : Form d) (v w u : Vec) : Prop where
  invertible : Function.Bijective (centeredMap v w u)
  tangent : centerA (centeredForm F v w u).A 0 = 0
  regular : centerC (centeredForm F v w u).A 0 ≠ 0
  simple : fderiv ℂ (centerA (centeredForm F v w u).A) 0 (1,0) ≠ 0

theorem normalize_center {v w u : Vec} (hv : v ≠ 0) (hu : pairing F v u ≠ 0)
    (hw : pairing F v w = 0) (hj : firstJet F v w w ≠ 0) :
    NormalizedCenter F v w u := by
  have hder : deriv (contact F v w) 0 ≠ 0 := by simpa [contact_deriv] using hj
  have hn (a : ℂ) : w ≠ a • v := by
    intro he
    have hz : contact F v w = fun _ => 0 := by
      funext z
      rw [contact,he,smul_smul]
      rw [show (z*a) • v + v = (z*a+1) • v by rw [add_smul,one_smul],
        pairing_hom,pairing_smul,show pairing F v v = 0 from F.radial _]
      simp
    exact hder (by rw [hz,deriv_const])
  have hker (t : Vec) (ht : centeredMap v w u t = 0) : t = 0 := by
    rw [centeredMap_apply] at ht
    have h := congrArg (pairing F v) ht
    rw [pairing_add,pairing_add,pairing_smul,pairing_smul,pairing_smul,
      hw,show pairing F v v = 0 from F.radial _,show pairing F v 0 = 0 by simp [pairing]] at h
    simp only [mul_zero,zero_add,add_zero] at h
    have h₁ := (mul_eq_zero.mp h).resolve_right hu
    rw [h₁,zero_smul,add_zero] at ht
    have h₀ : t 0 = 0 := by
      by_contra hne
      apply hn ((t 0)⁻¹ * (-t 2))
      rw [← smul_smul,neg_smul,← eq_neg_of_add_eq_zero_left ht,inv_smul_smul₀ hne]
    rw [h₀,zero_smul,zero_add] at ht
    have h₂ := (smul_eq_zero.mp ht).resolve_right hv
    funext i
    match i with
    | 0 => exact h₀
    | 1 => exact h₁
    | 2 => exact h₂
  have hi : Function.Injective (centeredMap v w u).toLinearMap := by
    intro a b hab
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr hab))
  refine ⟨⟨hi,LinearMap.surjective_of_injective hi⟩,?_,?_,?_⟩
  · change pairing F (centeredMap v w u ![0,0,1]) w = 0
    simpa [centeredMap_apply] using hw
  · change pairing F (centeredMap v w u ![0,0,1]) u ≠ 0
    simpa [centeredMap_apply] using hu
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
    rw [he] at hh
    exact hh ▸ hder

/-- Normalization for the exceptional residue is possible in each regular
neighborhood. This does not impose genericity on the other contacts. -/
theorem normalized_center_near (hn : ∀ L, ¬ F.Invariant L) (hx : x ≠ 0) (hr : F.A x ≠ 0)
    {U : Set Vec} (hU : U ∈ 𝓝 x) :
    ∃ v ∈ U, ∃ w u, NormalizedCenter F v w u := by
  obtain ⟨v,hv,w,u,h₀,h₁,h₂,h₃⟩ := noninflection_near hn hx hr hU
  exact ⟨v,hv,w,u,normalize_center h₀ h₁ h₂ h₃⟩


/-- Choose a normalized center off a proper compact regular saturated set.
The additional requirements on the pencil's other fibers, such as avoiding
lines through pairs of singularities, are separate from this conclusion. -/
theorem normalized_center_off {ι : Type*} {B : Levi.FlowBox.Boxes P ι} {K : Set P}
    (h : Presents F B) (hK : B.atlas.RegularCompact K) (hproper : K ≠ univ) :
    ∃ v : Vec, v ≠ 0 ∧ point v ∉ K ∧ ∃ w u, NormalizedCenter F v w u := by
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr hproper
  obtain ⟨a,ha,rfl⟩ := mk_surjective p
  let U := {v : Vec | v ≠ 0 ∧ point v ∉ K}
  have hU (v : Vec) (hv : v ∈ U) : U ∈ 𝓝 v :=
    inter_mem (continuousAt_id.eventually_ne (show id v ≠ 0 from hv.1))
      ((continuousAt_point hv.1).preimage_mem_nhds
        (hK.compact.isClosed.isOpen_compl.mem_nhds hv.2))
  have ha' : a ∈ U := ⟨ha,by rwa [point_eq ha]⟩
  have hex : ∃ x ∈ U, F.A x ≠ 0 := by
    by_contra hn
    obtain ⟨q,hq⟩ := hK.nonempty
    obtain ⟨b,hb,rfl⟩ := mk_surjective q
    apply (h.regular b hb).mp (hK.regular hq)
    funext j
    have hz : (fun v => F.A v j) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [hU a ha'] with v hv
      exact congrFun (show F.A v = 0 from by_contra fun he => hn ⟨v,hv,he⟩) j
    have hf : AnalyticOnNhd ℂ (fun v => F.A v j) univ := fun v _ => F.analytic j v
    exact congrFun (hf.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz) b
  obtain ⟨x,hx,hr⟩ := hex
  obtain ⟨v,hv,w,u,hc⟩ := normalized_center_near (no_invariant_line h hK) hx.1 hr (hU x hx)
  exact ⟨v,hv.1,hv.2,w,u,hc⟩

end Levi.ConePencil
