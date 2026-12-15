import Levi.BundleLift
import Levi.BundleVertical
import Levi.BundleDensity
import Levi.BundleGauge
import Levi.BundlePairing

/-!
# Transverse factor in the curvature of the corrected connection

The transverse density is constant on each plaque. Its logarithm can
therefore be omitted in the lifted leaf covector. In an adapted frame
the difference of the two forms is a multiple of the transverse
differential. Its exterior derivative has the same transverse factor,
and changing back to the homogeneous frame preserves this curvature.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

theorem box_beta (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w : Vec, (fderiv ℝ (box B i) v w).2 = c * beta F v w := by
  obtain ⟨c,hc,hd⟩ := h.differential i v hv hi
  refine ⟨c,hc,fun w => ?_⟩
  have hg : HasDerivAt (fun z : ℂ => v + z • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const w).const_add v
  have hb : HasFDerivAt (box B i) (fderiv ℂ (box B i) v) v :=
    (analytic_box h hv hi).differentiableAt.hasFDerivAt
  have ht := (hasFDerivAt_snd.comp v hb).comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [(hb.restrictScalars ℝ).fderiv,beta_eval]
  exact ht.unique (hd _ 0 w (by simp) hg)

def adapted (h : Presents F B) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ)
    (u : P → ℝ) (i : I) (x : P) :=
  (background h).b i x + ((background h).offset K j χ x + u x)

theorem adapted_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    SmoothScalarAt (adapted h K j χ u i) x :=
  ((background h).smooth_b i x hi).add
    (((background h).smooth_offset h.smoothPull hk (disk_lifting hk) A x hx).add (hu.1 x hx))

theorem adapted_eta (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) (b : PlanePair → ℂ) :
    eta (plaques h K j χ u i) b (B.e i x) =
      eta (adapted h K j χ u i ∘ (B.e i).symm) b (B.e i x) := by
  have he : change B i i =ᶠ[𝓝 (B.e i x)] id := by
    filter_upwards [(B.e i).open_target.eventually_mem ((B.e i).map_source hi)] with y hy
    exact (B.e i).right_inv hy
  have hd := ((hasFDerivAt_id (𝕜 := ℂ) (B.e i x)).congr_of_eventuallyEq he).fderiv
  have hL (w : ℂ) : fderiv ℝ (plaques h K j χ u i) (B.e i x) (w,0) =
      fderiv ℝ (adapted h K j χ u i ∘ (B.e i).symm) (B.e i x) (w,0) := by
    have H := leaf_of_shift h hi hi
      ((background h).smooth_corrected_error h hk (disk_lifting hk) A hu hi hx)
      (adapted_smooth h hk A hu hi hx) (c := -Real.log (boxDensity B K i x))
      (by
        filter_upwards with y hy
        simp only [Pi.add_apply,Background.localError,Background.errorLog,adapted,boxDensity,hy]
        ring) w
    rw [hd] at H
    exact H
  apply ContinuousLinearMap.ext
  intro w
  rw [eta_eval,eta_eval,complexPart,complexPart,hL,hL]

theorem star_form (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∑ l, χ l (point v) = 1) :
    let q := adapted h K j χ u i ∘ (B.e i).symm
    (dc (adapted h K j χ u i ∘ point) - liftedEta h K j χ u) v =
      pull (box B i) (dc q - eta q (blend B j χ i)) v := by
  let q := adapted h K j χ u i ∘ (B.e i).symm
  have he : adapted h K j χ u i ∘ point =ᶠ[𝓝 v] q ∘ box B i := by
    filter_upwards [(continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi)]
      with w hw
    simp only [q,box,Function.comp_apply,(B.e i).left_inv hw]
  have hq : ContDiffAt ℝ ∞ q (box B i v) := h.weight_pull_box hi (adapted_smooth h hk A hu hi hx)
  have hh : liftedEta h K j χ u v = pull (box B i) (eta q (blend B j χ i)) v := by
    rw [liftedEta,combine_eq h A hv hi hs (fun _ _ ht hw => leaf_agree h hk A hu ht hw hx)]
    unfold pull box
    rw [Function.comp_apply,adapted_eta h hk A hu hi hx]
  rw [Pi.sub_apply,dc_germ he,dc_pull (g := box B i) (analytic_box h hv hi).differentiableAt
    (hq.differentiableAt (by simp)),hh]
  apply ContinuousLinearMap.ext
  intro w
  rfl

theorem star_point (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∑ l, χ l (point v) = 1) :
    ∃ c : ℂ, ∀ w : Vec,
      (dc ((fun x => (background h).b i x + ((background h).offset K j χ x + u x)) ∘ point) -
        liftedEta h K j χ u) v w = c * beta F v w := by
  obtain ⟨c,_,hc⟩ := box_beta h hv hi
  let q := adapted h K j χ u i ∘ (B.e i).symm
  refine ⟨verticalCoeff q (blend B j χ i) (box B i v) * c,fun w => ?_⟩
  change (dc (adapted h K j χ u i ∘ point) - liftedEta h K j χ u) v w = _
  rw [star_form h hk A hu hv hi hx hs,vertical_eq]
  change verticalCoeff q (blend B j χ i) (box B i v) * (fderiv ℝ (box B i) v w).2 = _
  rw [hc,mul_assoc]

theorem adapted_curvature (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ) :
    dOne (dc (potential (twist d) (fun x => (background h).offset K j χ x + u x)) -
      liftedEta h K j χ u) v =
      dOne (dc (adapted h K j χ u i ∘ point) - liftedEta h K j χ u) v := by
  let r := fun x => (background h).offset K j χ x + u x
  have hr : ContDiffAt ℝ ∞ (r ∘ point) v := smooth_lift hv
    (((background h).smooth_offset h.smoothPull hk (disk_lifting hk) A _ hx).add (hu.1 _ hx))
  have hm := model_smooth (twist d) hv
  have hb := smooth_lift hv ((background h).smooth_b i _ hi)
  have h₁ : ContDiffAt ℝ ∞ (potential (twist d) r) v := hm.add hr
  have h₂ : ContDiffAt ℝ ∞ (adapted h K j χ u i ∘ point) v := hb.add hr
  have hη := (lifted_smooth h hk A hu v hv hx).differentiableAt (by simp)
  rw [dOne_sub (dc_smooth h₁ |>.differentiableAt (by simp)) hη,
    dOne_sub (dc_smooth h₂ |>.differentiableAt (by simp)) hη]
  have hL := dOne_dc_add_mul hm hr 1
  have hR := dOne_dc_add_mul hb hr 1
  simp only [one_mul] at hL hR
  rw [← logFrame_curvature h hv hi] at hR
  exact congrArg (fun D => D - dOne (liftedEta h K j χ u) v) (hL.trans hR.symm)

theorem star_at (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∀ᶠ y in 𝓝 (point v), ∑ l, χ l y = 1) :
    ∃ R : Vec → ℂ, ∀ a b : Vec,
      dOne (dc (potential (twist d) (fun x => (background h).offset K j χ x + u x)) -
        liftedEta h K j χ u) v a b = R a * beta F v b - R b * beta F v a := by
  let q := adapted h K j χ u i ∘ (B.e i).symm
  let g := blend B j χ i
  have hq : ContDiffAt ℝ ∞ q (box B i v) := h.weight_pull_box hi (adapted_smooth h hk A hu hi hx)
  have hg : ContDiffAt ℝ ∞ g (box B i v) := blend_smooth h A hi
  have hb : ContDiffAt ℝ 2 (box B i) v :=
    (analytic_box h hv hi).contDiffAt.restrict_scalars ℝ
  have he : dc (adapted h K j χ u i ∘ point) - liftedEta h K j χ u =ᶠ[𝓝 v]
      pull (box B i) (dc q - eta q g) := by
    filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
      (continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi),
      (continuousAt_point hv).eventually (hk.compact.isClosed.isOpen_compl.eventually_mem hx),
      (continuousAt_point hv).eventually hs] with w hw hi' hx' hs'
    exact star_form (v := w) h hk A hu hw hi' hx' hs'
  obtain ⟨c,_,hc⟩ := box_beta h hv hi
  refine ⟨fun a => fderiv ℝ (verticalCoeff q g) (box B i v) (fderiv ℝ (box B i) v a) * c,
    fun a b => ?_⟩
  rw [adapted_curvature h hk A hu hv hi hx,dOne_germ he,
    dOne_pull hb (vertical_diff hq hg),vertical_dOne hq hg,hc,hc,mul_assoc,mul_assoc]

theorem star_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, ∀ v : Vec, v ≠ 0 → point v = y →
      ∃ R : Vec → ℂ, ∀ a b : Vec,
        dOne (dc (potential (twist d) (fun x => (background h).offset K j χ x + u x)) -
          liftedEta h K j χ u) v a b = R a * beta F v b - R b * beta F v a := by
  apply eventually_inf_principal.mpr
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  filter_upwards [(B.e i).open_source.eventually_mem hi,
    eventually_eventually_nhds.mpr (eventually_nhdsSet_iff_forall.mp A.sum x hx)]
    with y hi' hs hy v hv he
  subst y
  exact star_at h hk A hu hv hi' hy hs

end Levi.CP2.Bundle
