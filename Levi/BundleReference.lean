import Levi.BundleGlobal
import Levi.BundleLift
import Levi.BundleVertical

/-! # An adapted reference connection and the two statements of (6.5) -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

def baseLog (h : Presents F B) (i : I) := (background h).b i ∘ (B.e i).symm

def referenceShift (h : Presents F B) (j : Fin n → I) (χ : Fin n → P → ℝ) :=
  combine B j χ (baseLog h)

def referenceB (h : Presents F B) (j : Fin n → I) (χ : Fin n → P → ℝ) :=
  canonical (twist d) - referenceShift h j χ

theorem baseLog_smooth (h : Presents F B) (hi : x ∈ (B.e i).source) :
    ContDiffAt ℝ ∞ (baseLog h i) (B.e i x) :=
  h.weight_pull_box hi ((background h).smooth_b i x hi)

theorem shift_basic (h : Presents F B) (A : BoxPartition B K j χ) :
    Basic (referenceShift h j χ) :=
  combine_basic h A (fun _ _ hi => baseLog_smooth h hi)

theorem reference_smooth (h : Presents F B) (A : BoxPartition B K j χ) :
    SmoothOff ∅ (referenceB h j χ) :=
  smooth_sub (canonical_smooth _) (shift_basic h A).1

theorem reference_local (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hs : ∑ l, χ l (point v) = 1) :
    (dc ((background h).b i ∘ point) - referenceShift h j χ) v =
      pull (box B i) (dc (baseLog h i) - eta (baseLog h i) (blend B j χ i)) v := by
  have he : (background h).b i ∘ point =ᶠ[𝓝 v] baseLog h i ∘ box B i := by
    filter_upwards [(continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi)]
      with w hw
    simp only [baseLog,box,Function.comp_apply,(B.e i).left_inv hw]
  have hd : DifferentiableAt ℂ (box B i) v := (analytic_box h hv hi).differentiableAt
  have hq : DifferentiableAt ℝ (baseLog h i) (box B i v) :=
    (baseLog_smooth h hi).differentiableAt (by simp)
  have hc := combine_eq h A (q := baseLog h) hv hi hs (fun _ _ ht hw => background_agree h ht hw)
  rw [Pi.sub_apply,dc_germ he,dc_pull hd hq,referenceShift,hc]
  apply ContinuousLinearMap.ext
  intro u
  rfl

theorem reference_vertical (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hs : ∀ᶠ y in 𝓝 (point v), ∑ l, χ l y = 1) (a b : Vec) :
    dOne (referenceB h j χ) v a b =
      dOne (dc (baseLog h i) - eta (baseLog h i) (blend B j χ i)) (box B i v)
        (fderiv ℝ (box B i) v a) (fderiv ℝ (box B i) v b) := by
  have he : dc ((background h).b i ∘ point) - referenceShift h j χ =ᶠ[𝓝 v]
      pull (box B i) (dc (baseLog h i) - eta (baseLog h i) (blend B j χ i)) := by
    filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
      (continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi),
      (continuousAt_point hv).eventually hs] with w hw hw' hw''
    exact reference_local h A hw hw' hw''
  have h₁ := (canonical_smooth (twist d) v hv (by simp)).differentiableAt (by simp)
  have h₂ := ((shift_basic h A).1 v hv (by simp)).differentiableAt (by simp)
  have h₃ := (dc_smooth (smooth_lift hv ((background h).smooth_b i _ hi))).differentiableAt (by simp)
  have hf : ContDiffAt ℝ 2 (box B i) v := (analytic_box h hv hi).contDiffAt.restrict_scalars ℝ
  rw [referenceB,dOne_sub h₁ h₂,logFrame_curvature h hv hi,← dOne_sub h₃ h₂,dOne_germ he]
  exact dOne_pull hf (vertical_diff (baseLog_smooth h hi) (blend_smooth h A hi)) a b

theorem reference_null (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hs : ∀ᶠ y in 𝓝 (point v), ∑ l, χ l y = 1) (a b c e : Vec) :
    let D := dOne (referenceB h j χ) v
    wedge D D a b c e = 0 := by
  simp only [wedge,reference_vertical h A hv hi hs]
  exact vertical_wedge (baseLog_smooth h hi) (blend_smooth h A hi) _ _ _ _

theorem reference_vanish (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) {g : P → ℝ} (hg : Glued (referenceB h j χ) (referenceB h j χ) g) :
    ∀ᶠ y in 𝓝ˢ K, g y = 0 := by
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  have hs := eventually_nhdsSet_iff_forall.mp A.sum x hx
  filter_upwards [hs.eventually_nhds,(B.e i).open_source.eventually_mem hi] with y hy hy'
  obtain ⟨m,hm⟩ := chart_cover y
  let z := chart m y
  have hn := rep_ne m z
  have he : point (rep m z) = y := (point_eq hn).trans ((chart m).left_inv hm)
  have hv := reference_null h A hn (i := i) (by rwa [he]) (by rw [he]; exact hy)
  have hd := ((reference_smooth h A) _ hn (by simp)).differentiableAt (by simp)
  have hf : ContDiffAt ℝ 2 (rep m) z := (rep_analytic m z).contDiffAt.restrict_scalars ℝ
  have hz : topPair (chartForm (referenceB h j χ) m) (chartForm (referenceB h j χ) m) z = 0 := by
    have ht := hv (fderiv ℝ (rep m) z (1,0)) (fderiv ℝ (rep m) z (Complex.I,0))
      (fderiv ℝ (rep m) z (0,1)) (fderiv ℝ (rep m) z (0,Complex.I))
    simp only [wedge] at ht
    simp only [topPair,top,wedge,chartForm,dOne_pull hf hd,ht,Complex.zero_re,neg_zero]
  rw [hg m z,show (chart m).symm z = y from (chart m).left_inv hm] at hz
  exact (mul_eq_zero.mp hz).resolve_left (chartDensity_pos _).ne'

theorem equation_6_5 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    ∃ g : P → ℝ, Continuous g ∧ Glued (referenceB h j χ) (referenceB h j χ) g ∧
      (∀ᶠ y in 𝓝ˢ K, g y = 0) ∧ (∫ x, g x ∂fs) = 4 * Real.pi^2 * twist d ^ 2 := by
  obtain ⟨g,hg,he,hi⟩ := chern_square (twist d) (shift_basic h A)
  exact ⟨g,hg,he,reference_vanish h hk A he,hi⟩

end Levi.CP2.Bundle
