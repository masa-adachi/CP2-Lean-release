import Levi.ProjectiveClosure
import Levi.Reduced

/-!
# An explicit global presentation

The pencil of lines through [0:0:1] has homogeneous form
X₀ dX₁ − X₁ dX₀. In the charts X₀ ≠ 0 and X₁ ≠ 0 the ratios X₁/X₀
and X₀/X₁ are transverse integrals. All translates of the unit bidisc
give normalized flow boxes. This constructs all data of a presentation.
-/

noncomputable section
namespace Levi.CP2.Pencil
open Set Filter Topology Metric Levi.FlowBox

abbrev W := ℂ × ℂ
abbrev Index := Bool × W

def pivot (b : Bool) : Fin 3 := if b then 1 else 0

def order (b : Bool) : W ≃ₜ W :=
  if b then Homeomorph.refl W else Homeomorph.prodComm ℂ ℂ

def move (i : Index) : W ≃ₜ W := (order i.1).trans (Homeomorph.subRight i.2)

theorem order_hol (b : Bool) (w : W) : AnalyticAt ℂ (order b) w := by
  cases b
  · exact analyticAt_snd.prod analyticAt_fst
  · exact analyticAt_id

theorem move_hol (i : Index) (w : W) : AnalyticAt ℂ (move i) w :=
  (order_hol i.1 w).sub (analyticAt_const (v := i.2))

theorem move_inv_hol (i : Index) (w : W) : AnalyticAt ℂ (move i).symm w := by
  have h : AnalyticAt ℂ (fun z => z + i.2) w := analyticAt_id.add analyticAt_const
  have ho : (order i.1).symm = order i.1 := by cases i.1 <;> rfl
  change AnalyticAt ℂ ((order i.1).symm ∘ (fun z => z + i.2)) w
  rw [ho]
  exact (order_hol i.1 _).comp h

def D := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1

def e (i : Index) : PartialHomeomorph P W :=
  ((((chart (pivot i.1)).transHomeomorph (move i)).symm).restrOpen D
    (isOpen_ball.prod isOpen_ball)).symm

theorem target (i : Index) : (e i).target = D := by
  change (move i).symm ⁻¹' (univ : Set W) ∩ D = D
  rw [preimage_univ,univ_inter]

theorem source (i : Index) : (e i).source =
    (chart (pivot i.1)).source ∩ (e i) ⁻¹' D := rfl

theorem aff (i : Index) {p : P} (hp : p ∈ (e i).source)
    (j : Fin 3) (hj : p ∈ (chart j).source) :
    AnalyticAt ℂ (chart j ∘ (e i).symm) (e i p) := by
  have hi : p ∈ (chart (pivot i.1)).source := hp.1
  have he : (move i).symm (e i p) = chart (pivot i.1) p :=
    (move i).symm_apply_apply _
  apply AnalyticAt.comp (f := (move i).symm) (g := chart j ∘ (chart (pivot i.1)).symm)
    _ (move_inv_hol i _)
  rw [he]
  exact chart_transition _ _ p hi hj

theorem overlap (i j : Index) (p : P) (hi : p ∈ (e i).source) (hj : p ∈ (e j).source) :
    AnalyticAt ℂ (e j ∘ (e i).symm) (e i p) :=
  (move_hol j _).comp (aff i hi (pivot j.1) hj.1)

theorem ratio (i : Index) {v : Vec} (hv : v ≠ 0) :
    (e i (mk v hv)).2 = v (pivot (!i.1)) / v (pivot i.1) - i.2.2 := by
  change (order i.1 (chart (pivot i.1) (mk v hv))).2 - i.2.2 = _
  rw [chart_mk]
  cases i.1 <;> rfl

theorem trans (i j : Index) (p : P) (hi : p ∈ (e i).source) (_hj : p ∈ (e j).source) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (e i p).2 ∧
      ∀ᶠ y in 𝓝 p, (e j y).2 = φ (e i y).2 := by
  by_cases h : j.1 = i.1
  · refine ⟨fun t => t + i.2.2 - j.2.2, (analyticAt_id.add analyticAt_const).sub analyticAt_const, ?_⟩
    apply Eventually.of_forall
    intro y
    obtain ⟨v,hv,rfl⟩ := mk_surjective y
    simp only [ratio,h,sub_add_cancel]
  · have e' : j.1 = !i.1 := by
      revert h
      cases i.1 <;> cases j.1 <;> simp
    have hn : (e i p).2 + i.2.2 ≠ 0 := by
      obtain ⟨v,hv,rfl⟩ := mk_surjective p
      have hj := (chart_mem_iff (i := pivot j.1) hv).mp _hj.1
      rw [e'] at hj
      rw [ratio,sub_add_cancel]
      exact div_ne_zero hj ((chart_mem_iff hv).mp hi.1)
    refine ⟨fun t => (t + i.2.2)⁻¹ - j.2.2,
      ((analyticAt_id.add (analyticAt_const (v := i.2.2))).inv hn).sub analyticAt_const, ?_⟩
    apply Eventually.of_forall
    intro y
    obtain ⟨v,hv,rfl⟩ := mk_surjective y
    simp only [ratio,e',Bool.not_not,sub_add_cancel,inv_div]

def boxes : Boxes P Index where
  e := e
  target := target
  hol := overlap
  firstIntegral := trans

def form : Form 0 where
  A v := ![-v 1,v 0,0]
  entire := by
    intro j
    match j with
    | 0 => exact (differentiable_apply 1).neg
    | 1 => exact differentiable_apply 0
    | 2 => exact differentiable_const _
  hom := by
    intro c v j
    match j with
    | 0 => change -(c * v 1) = c ^ (0+1) * (-v 1); ring
    | 1 => change c * v 0 = c ^ (0+1) * v 0; ring
    | 2 => change 0 = c ^ (0+1) * 0; ring
  radial := by
    intro v
    rw [Fin.sum_univ_three]
    change -v 1 * v 0 + v 0 * v 1 + 0 * v 2 = 0
    ring

theorem regular (v : Vec) (hv : v ≠ 0) :
    boxes.atlas.regular (mk v hv) ↔ form.A v ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    have hne := (chart_mem_iff (i := pivot i.1) hv).mp
      (show mk v hv ∈ (e i).source from hi).1
    have h0 : v 0 = 0 := congrFun h 1
    have h1 : -v 1 = 0 := congrFun h 0
    apply hne
    cases i.1
    · exact h0
    · exact neg_eq_zero.mp h1
  · intro hn
    obtain ⟨b,hb⟩ : ∃ b : Bool, v (pivot b) ≠ 0 := by
      by_contra! h
      apply hn
      have h0 : v 0 = 0 := h false
      have h1 : v 1 = 0 := h true
      funext i
      match i with
      | 0 => exact neg_eq_zero.mpr h1
      | 1 => exact h0
      | 2 => rfl
    let z := order b (chart (pivot b) (mk v hv))
    refine ⟨(b,z), (chart_mem_iff hv).mpr hb, ?_⟩
    change z-z ∈ D
    rw [sub_self]
    exact ⟨mem_ball_self zero_lt_one,mem_ball_self zero_lt_one⟩

theorem eval (v w : Vec) : ∑ j, form.A v j * w j = -(v 1) * w 0 + v 0 * w 1 := by
  rw [Fin.sum_univ_three]
  change -(v 1) * w 0 + v 0 * w 1 + 0 * w 2 = _
  rw [zero_mul,add_zero]

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem numerical (v w : Vec) (b : Bool) :
    (w (pivot (!b)) * v (pivot b) - v (pivot (!b)) * w (pivot b)) / v (pivot b)^2 =
      (sign b / v (pivot b)^2) * ∑ j, form.A v j * w j := by
  rw [eval,div_mul_eq_mul_div]
  congr 1
  cases b
  · change w 1 * v 0 - v 1 * w 0 = 1 * _
    ring
  · change w 0 * v 1 - v 0 * w 1 = -1 * _
    ring

theorem presents : Presents form boxes := by
  refine ⟨lifted_of_affine (fun i _ hp j hj => aff i hp j hj),regular,?_⟩
  intro i v hv hs
  rw [point_eq hv] at hs
  have hp := (chart_mem_iff (i := pivot i.1) hv).mp
    (show mk v hv ∈ (e i).source from hs).1
  have hsg : sign i.1 ≠ 0 := by cases i.1 <;> simp [sign]
  refine ⟨sign i.1 / v (pivot i.1)^2, div_ne_zero hsg (pow_ne_zero 2 hp), ?_⟩
  intro γ t w ht hd
  have ha (k : Fin 3) : HasDerivAt (fun z => γ z k) (w k) t :=
    ((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t hd)
  have h' := ((ha (pivot (!i.1))).div (ha (pivot i.1)) (by rwa [ht])).sub_const i.2.2
  rw [ht,numerical] at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne (by rwa [ht] : γ t ≠ 0)] with z hz
  rw [point_eq hz]
  exact ratio i hz

def axis : Vec →L[ℂ] ℂ := ContinuousLinearMap.proj 0

theorem invariant : form.Invariant axis := by
  constructor
  · intro h
    have he : (1 : ℂ) = 0 := DFunLike.congr_fun h (1 : Vec)
    exact one_ne_zero he
  · intro v _ hv
    change v 0 = 0 at hv
    refine ⟨-v 1,fun w => ?_⟩
    rw [eval,hv,zero_mul,add_zero]
    rfl

theorem no_exceptional : ∀ K, ¬ boxes.atlas.Exceptional K :=
  presents.no_exceptional invariant

theorem closure_singular : ∀ p, boxes.atlas.regular p →
    (closure (boxes.atlas.leaf p) ∩ boxes.atlas.singular).Nonempty :=
  presents.leaf_closure invariant

theorem regular_example : boxes.atlas.regular (mk 1 one_ne_zero) := by
  apply (regular _ _).mpr
  intro h
  have he : (1 : ℂ) = 0 := congrFun h 1
  exact one_ne_zero he

def vertexVector : Vec := ![0,0,1]

theorem vertex_ne : vertexVector ≠ 0 := nonzero_of_coord (i := 2) one_ne_zero

def vertex := mk vertexVector vertex_ne

theorem singular : boxes.atlas.singular = {vertex} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := mk_surjective p
    have h : form.A v = 0 := by_contra fun hn => hp ((regular v hv).mpr hn)
    have h0 : v 0 = 0 := congrFun h 1
    have h1 : v 1 = 0 := neg_eq_zero.mp (congrFun h 0)
    have he : v = v 2 • vertexVector := by
      funext i
      match i with
      | 0 => change v 0 = v 2 * 0; rw [mul_zero,h0]
      | 1 => change v 1 = v 2 * 0; rw [mul_zero,h1]
      | 2 => change v 2 = v 2 * 1; rw [mul_one]
    have h2 : v 2 ≠ 0 := fun hz => hv (he.trans (by rw [hz,zero_smul]))
    exact ((mk_eq_iff vertex_ne hv).mpr ⟨_,h2,he⟩).symm
  · apply singleton_subset_iff.mpr
    intro hr
    apply (regular vertexVector vertex_ne).mp hr
    funext i
    match i with
    | 0 => exact neg_zero
    | 1 => rfl
    | 2 => rfl

theorem reduced : form.Reduced :=
  presents.reduced_of_finite (by rw [singular]; exact finite_singleton _)

theorem vertex_mem_closure {p : P} (hp : boxes.atlas.regular p) :
    vertex ∈ closure (boxes.atlas.leaf p) := by
  have h := closure_singular p hp
  rw [singular] at h
  obtain ⟨_,hx,rfl⟩ := h
  exact hx

theorem no_levi_flat (K : Set P) : ¬ boxes.LeviFlat K :=
  presents.no_levi_flat invariant

end Levi.CP2.Pencil
