import Levi.PencilSpatialJets

/-!
# Interior regularity of the reduced metric

For ΔU = A exp(2U) with smooth A, one joint derivative of U suffices.
The parameter derivative satisfies a linear equation with fiberwise
smooth coefficients. Differentiating the original equation in a
spatial direction and applying the same argument again controls the
second spatial derivatives without boundary estimates on their quotients.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Set Filter Topology Levi.Transverse MovingLimits Levi.CP2
open scoped ContDiff

namespace Spatial

variable {U V : ℂ → ℂ → ℝ} {W : Set (ℂ × ℂ)} {x : ℂ × ℂ} {z w e : ℂ} {n : ℕ}
  {f g : ℂ × ℂ → ℝ}

/-- The base derivative has n continuous spatial derivatives. -/
structure Jet (f : ℂ × ℂ → ℝ) (x : ℂ × ℂ) (e : ℂ) (n : ℕ) : Prop where
  joint : ContDiffAt ℝ 1 f x
  smooth : ContDiffAt ℝ ∞ (fun y => f (x.1,y)) x.2
  diff : ContDiffAt ℝ n (fun y => fderiv ℝ f (x.1,y) (e,0)) x.2

private theorem insert_spatial (x : ℂ × ℂ) :
    Tendsto (fun y => (x.1,y)) (𝓝 x.2) (𝓝 x) := tendsto_const_nhds.prodMk_nhds tendsto_id

namespace Jet

theorem of_smooth (h : ContDiffAt ℝ ∞ f x) : Jet f x e n := by
  have hi : ContDiffAt ℝ ∞ (fun y => (x.1,y)) x.2 := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨h.of_le (by simp),h.comp x.2 hi,
    (((h.fderiv_right (m := ∞) (by simp)).comp x.2 hi).clm_apply contDiffAt_const).of_le
      (WithTop.coe_le_coe.mpr le_top)⟩

theorem const (c : ℝ) : Jet (fun _ => c) x e n := of_smooth contDiffAt_const

theorem congr (h : Jet f x e n) (he : g =ᶠ[𝓝 x] f) : Jet g x e n := by
  refine ⟨h.joint.congr_of_eventuallyEq he,h.smooth.congr_of_eventuallyEq
    ((insert_spatial x).eventually he),h.diff.congr_of_eventuallyEq ?_⟩
  filter_upwards [(insert_spatial x).eventually he.eventually_nhds] with y hy
  rw [(show g =ᶠ[𝓝 (x.1,y)] f from hy).fderiv_eq]

theorem add (h : Jet f x e n) (k : Jet g x e n) : Jet (fun p => f p + g p) x e n := by
  refine ⟨h.joint.add k.joint,h.smooth.add k.smooth,(h.diff.add k.diff).congr_of_eventuallyEq ?_⟩
  filter_upwards [(insert_spatial x).eventually (h.joint.eventually (by simp)),
    (insert_spatial x).eventually (k.joint.eventually (by simp))] with y hy hy'
  rw [fderiv_add (hy.differentiableAt le_rfl) (hy'.differentiableAt le_rfl)]
  rfl

theorem mul (h : Jet f x e n) (k : Jet g x e n) : Jet (fun p => f p * g p) x e n := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨h.joint.mul k.joint,h.smooth.mul k.smooth,
    (((h.smooth.of_le hn).mul k.diff).add ((k.smooth.of_le hn).mul h.diff)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(insert_spatial x).eventually (h.joint.eventually (by simp)),
    (insert_spatial x).eventually (k.joint.eventually (by simp))] with y hy hy'
  rw [((hy.differentiableAt le_rfl).hasFDerivAt.mul (hy'.differentiableAt le_rfl).hasFDerivAt).fderiv]
  rfl

theorem exp (h : Jet f x e n) : Jet (fun p => Real.exp (f p)) x e n := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨h.joint.exp,h.smooth.exp,
    (((h.smooth.of_le hn).exp).mul h.diff).congr_of_eventuallyEq ?_⟩
  filter_upwards [(insert_spatial x).eventually (h.joint.eventually (by simp))] with y hy
  rw [(hy.differentiableAt le_rfl).hasFDerivAt.exp.fderiv]
  rfl

end Jet

namespace First

theorem of_transfer (ho : IsOpen W) (hs : ∀ x ∈ W, ContDiffAt ℝ ∞ (U x.1) x.2)
    (he : ∀ x ∈ W, planarLap (U x.1) x.2 = V x.1 x.2)
    (hc : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry U) x)
    (ht : ∀ x ∈ W, ∀ e n, Jet (Function.uncurry U) x e n → Jet (Function.uncurry V) x e n) :
    First U V W := by
  refine ⟨ho,hs,he,hc,?_,fun x hx e n h => (ht x hx e n ⟨hc x hx,hs x hx,h⟩).diff⟩
  intro x hx
  apply (ht x hx 1 0 ?_).joint
  have hi : ContDiffAt ℝ 0 (fun y => (x.1,y)) x.2 := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨hc x hx,hs x hx,(((hc x hx).fderiv_right (m := 0) (by simp)).comp x.2 hi).clm_apply
    contDiffAt_const⟩

theorem jet (H : First U V W) (hx : x ∈ W) (e : ℂ) (n : ℕ) :
    Jet (Function.uncurry U) x e n :=
  ⟨H.value x hx,H.smooth x hx,((H.smooth_base hx e).1.of_le (WithTop.coe_le_coe.mpr le_top))⟩

end First

def source (A : ℂ × ℂ → ℝ) (U : ℂ → ℂ → ℝ) (z w : ℂ) :=
  A (z,w) * Real.exp (2 * U z w)

variable {A : ℂ × ℂ → ℝ}

theorem first_source (ho : IsOpen W) (hs : ∀ x ∈ W, ContDiffAt ℝ ∞ (U x.1) x.2)
    (he : ∀ x ∈ W, planarLap (U x.1) x.2 = source A U x.1 x.2)
    (hc : ∀ x ∈ W, ContDiffAt ℝ 1 (Function.uncurry U) x)
    (ha : ∀ x ∈ W, ContDiffAt ℝ ∞ A x) : First U (source A U) W :=
  First.of_transfer ho hs he hc fun x hx _ _ hu =>
    (Jet.of_smooth (ha x hx)).mul (((Jet.const 2).mul hu).exp)

theorem directional_source (H : First U (source A U) W)
    (ha : ∀ x ∈ W, ContDiffAt ℝ ∞ A x) (a : ℂ) :
    First (directional U a) (directional (source A U) a) W := by
  have G := H.differentiated a
  refine First.of_transfer G.opened G.smooth G.equation
    (fun x hx => (H.directional_C1 a).contDiffAt (G.opened.mem_nhds hx)) ?_
  intro x hx e n hv
  have hA : Jet A x e n := Jet.of_smooth (ha x hx)
  have hA' : Jet (fun y => fderiv ℝ A y (0,a)) x e n :=
    Jet.of_smooth (((ha x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have hu := ((Jet.const 2).mul (H.jet hx e n)).exp
  apply ((hA.mul (hu.mul ((Jet.const 2).mul hv))).add (hu.mul hA')).congr
  filter_upwards [H.opened.mem_nhds hx] with y hy
  change directional (source A U) a y.1 y.2 = _
  rw [spatial_eq (H.rhs y hy) a]
  have h1 := ((ha y hy).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((H.value y hy).differentiableAt le_rfl).hasFDerivAt
  change fderiv ℝ (fun p => A p * Real.exp (2 * Function.uncurry U p)) y (0,a) =
    A y * (Real.exp (2 * U y.1 y.2) * (2 * directional U a y.1 y.2)) +
    Real.exp (2 * U y.1 y.2) * fderiv ℝ A y (0,a)
  rw [(h1.mul (h2.const_mul 2).exp).fderiv,spatial_eq (H.value y hy) a]
  rfl

open private split_real from Levi.PencilParameter
open private wir_real MixedRegular.combine from Levi.PencilChamber

namespace First

theorem mixed (H : First U V W) (hx : (z,w) ∈ W) :
    MixedRegular (fun p => (U p.1 p.2 : ℂ)) z w := by
  have hm := H.opened.mem_nhds hx
  refine ⟨ofRealCLM.contDiff.contDiffAt.comp (z,w) (H.value _ hx),?_⟩
  have hd : ContDiffAt ℝ 1 (spatial U) (z,w) := by
    have ha := ((H.directional_C1 1).contDiffAt hm).smul (contDiffAt_const (c := reCLM))
    have hb := ((H.directional_C1 I).contDiffAt hm).smul (contDiffAt_const (c := imCLM))
    apply (ha.add hb).congr_of_eventuallyEq
    exact Eventually.of_forall fun p => split_real (spatial U p)
  apply ((contDiffAt_const (c := ofRealCLM)).clm_comp hd).congr_of_eventuallyEq
  filter_upwards [hm] with x hx'
  exact (ofRealCLM.hasFDerivAt.comp x.2
    ((H.smooth x hx').differentiableAt (by simp)).hasFDerivAt).fderiv

theorem base_regular (H : First U V W) (hx : (z,w) ∈ W) :
    ContDiffAt ℝ ∞ (baseU (Function.uncurry U) z) w := by
  have hs (e : ℂ) := ofRealCLM.contDiff.contDiffAt.comp w (H.smooth_base hx e).1
  apply (((hs 1).sub ((hs I).const_smul I)).div_const 2).congr_of_eventuallyEq
  filter_upwards [(insert_spatial (z,w)).eventually (H.opened.mem_nhds hx)] with y hy
  have ht := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const y z)
  have hu := ((H.value (z,y) hy).differentiableAt le_rfl).hasFDerivAt.comp z ht
  have he := wir_real hu.differentiableAt
  rw [hu.differentiableAt.lineDeriv_eq_fderiv,hu.differentiableAt.lineDeriv_eq_fderiv,
    hu.fderiv] at he
  exact he

theorem gradient_regular (H : First U (source A U) W) (ha : ∀ x ∈ W, ContDiffAt ℝ ∞ A x)
    (hx : (z,w) ∈ W) :
    MixedRegular (fun p => fiberU (Function.uncurry U) p.1 p.2) z w := by
  have hm (a : ℂ) := (directional_source H ha a).mixed hx
  apply MixedRegular.combine (hm 1) (hm I)
  filter_upwards [H.opened.mem_nhds hx] with y hy
  have hd := (H.smooth y hy).differentiableAt (by simp)
  have he := wir_real hd
  rw [hd.lineDeriv_eq_fderiv,hd.lineDeriv_eq_fderiv] at he
  exact he

end First
end Spatial

namespace SolvedPencil
variable {d : ℕ} {F : Form d} {M : Set P} {t s : ℂ}

/-- All three interior regularity requirements in the variation formula
follow from the joint C¹ property of the scalar metric in the chart. -/
theorem regularity (S : SolvedPencil F M) (a : ℂ) (hM : IsClosed M)
    (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∉ M)
    (hk : IsClosed (badParameters F M)) (h : ContDiffAt ℝ 1 (S.localU a) (t,s)) :
    MixedRegular (fun p => (S.localU a p : ℂ)) t s ∧
    MixedRegular (fun p => fiberU (S.localU a) p.1 p.2) t s ∧
    ContDiffAt ℝ ∞ (baseU (S.localU a) t) s := by
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp
    ((regular_chart a hM ht hm hk).and (h.eventually (by simp)))
  let A := fun p : ℂ × ℂ => 4 * ‖omittedP F p.1 a p.2‖ ^ 2
  have ha (x) (_ : x ∈ W) : ContDiffAt ℝ ∞ A x :=
    contDiffAt_const.mul (((omittedFamily_holP F a (S.localU a) x).contDiffAt.restrict_scalars ℝ).norm_sq ℂ)
  have hs (x) (hy : x ∈ W) := S.local_smooth a (hW hy).1.1 (hW hy).1.2
  have H := Spatial.first_source (A := A) (U := Function.curry (S.localU a)) ho hs
    (fun x hy => S.local_equation a (hW hy).1.1 (hW hy).1.2 hM (hs x hy))
    (fun _ hy => (hW hy).2) ha
  exact ⟨H.mixed hx,H.gradient_regular ha hx,H.base_regular hx⟩

end SolvedPencil
end Levi.ConePencil
