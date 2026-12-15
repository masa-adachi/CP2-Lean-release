import Levi.BundleNorm
import Levi.BundlePull

/-!
# Comparing the global form with its local representative

Choose a smooth nonvanishing lift of the inverse flow box. On that lift
the one-form costs one factor of the derivative of the forward chart,
and the two-form costs two factors. Both factors stay bounded near the
trace, independently of the derivatives of the one-form there.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {K : Set P}
    {i : I} {x : P} {a : One Vec} {b : One PlanePair}

private def factor (f : Vec → PlanePair) (w : Vec) : ℝ :=
  Real.sqrt (weight w) * ‖fderiv ℝ f w‖ + 2 * weight w * ‖fderiv ℝ f w‖ ^ 2

private theorem factor_cont {f : Vec → PlanePair} {w : Vec} (hf : ContDiffAt ℝ 2 f w) :
    ContinuousAt (factor f) w := by
  have hd := (hf.fderiv_right (m := 0) (by norm_num)).continuousAt.norm
  have hw := (weight_smooth w).continuousAt
  exact (hw.sqrt.mul hd).add ((continuousAt_const.mul hw).mul (hd.pow 2))

private theorem pull_cost {f : Vec → PlanePair} {w : Vec} {C : ℝ} (hw : w ≠ 0)
    (hf : ContDiffAt ℝ 2 f w) (hb : ContDiffAt ℝ 1 b (f w))
    (hC : factor f w ≤ C) (he : a =ᶠ[𝓝 w] pull f b) :
    |Real.sqrt (weight w) * ‖a w‖| ≤ C * ‖b (f w)‖ ∧
      |weight w * ‖dOne a w‖| ≤ C * ‖fderiv ℝ b (f w)‖ := by
  have hp := (weight_pos hw).le
  have hd : ‖dOne b (f w)‖ ≤ 2 * ‖fderiv ℝ b (f w)‖ := by
    unfold dOne
    refine (norm_sub_le (fderiv ℝ b (f w)) (fderiv ℝ b (f w)).flip).trans_eq ?_
    rw [ContinuousLinearMap.opNorm_flip,two_mul]
  rw [dOne_germ he,he.self_of_nhds]
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg hp (norm_nonneg (dOne (pull f b) w)))]
  unfold factor at hC
  constructor
  · calc
      _ ≤ Real.sqrt (weight w) * (‖b (f w)‖ * ‖fderiv ℝ f w‖) :=
        mul_le_mul_of_nonneg_left (pull_le _ _ _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (weight w) * ‖fderiv ℝ f w‖) * ‖b (f w)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (by positivity)).trans hC) (norm_nonneg _)
  · calc
      _ ≤ weight w * (2 * ‖fderiv ℝ b (f w)‖ * ‖fderiv ℝ f w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((dOne_pull_le hf (hb.differentiableAt le_rfl)).trans
          (mul_le_mul_of_nonneg_right hd (sq_nonneg _))) hp
      _ = (2 * weight w * ‖fderiv ℝ f w‖ ^ 2) * ‖fderiv ℝ b (f w)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity)).trans hC) (norm_nonneg (fderiv ℝ b (f w)))

theorem pull_comparison
    (h : Presents F B) (hk : B.atlas.Witness K) (hi : x ∈ (B.e i).source)
    (ha : Equivariant K a) (hs : SmoothOff K a)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v : Vec, v ≠ 0 → point v = y → y ∈ Kᶜ → a v = pull (box B i) b v)
    (hb : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x), ContDiffAt ℝ 1 b z) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      |size a ((B.e i).symm z)| ≤ C * ‖b z‖ ∧
      |dSize a ((B.e i).symm z)| ≤ C * ‖fderiv ℝ b z‖ := by
  obtain ⟨U,H,hH,hx⟩ := lift_exists h ((B.e i).map_source hi)
  obtain ⟨V,hV,ho,hxV⟩ := eventually_nhds_iff.mp hg
  have hf (z) (hz : z ∈ U) : ContDiffAt ℝ 2 (box B i) (H z) := by
    have hi' : point (H z) ∈ (B.e i).source := by
      rw [(hH.2.2 z hz).2.2]
      exact (B.e i).map_target (hH.2.1 hz)
    exact (analytic_box h (hH.2.2 z hz).2.1 hi').contDiffAt.restrict_scalars ℝ
  have hc := (factor_cont (hf _ hx)).comp (hH.2.2 _ hx).1.continuousAt
  let C := factor (box B i) (H (B.e i x)) + 1
  have hC : ∀ᶠ z in 𝓝 (B.e i x), factor (box B i) (H z) ≤ C :=
    hc.eventually (ge_mem_nhds (lt_add_one _))
  have hy := offTrace_symm_tendsto hk.saturated hi
  refine ⟨C,?_⟩
  filter_upwards [hb,hC.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (hH.1.mem_nhds hx),hy.eventually eventually_mem_nhdsWithin,
    hy.eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxV))] with z hb' hC' hz hy' hzV
  obtain ⟨_,hn,he⟩ := hH.2.2 z hz
  have hK : point (H z) ∈ Kᶜ := by rwa [he]
  have hbox : box B i (H z) = z := by
    rw [box,Function.comp_apply,he,(B.e i).right_inv (hH.2.1 hz)]
  have heq : a =ᶠ[𝓝 (H z)] pull (box B i) b := by
    have hv : point (H z) ∈ V := by rwa [he]
    filter_upwards [continuousAt_id.eventually_ne (show id (H z) ≠ 0 from hn),
      (continuousAt_point hn).eventually (ho.eventually_mem hv),
      (continuousAt_point hn).eventually (hk.compact.isClosed.isOpen_compl.eventually_mem hK)]
      with w hw hwV hwK
    exact hV _ hwV w hw rfl hwK
  rw [← he,size_eq ha hn hK,dSize_eq hk.compact.isClosed ha hs hn hK]
  have hb'' : ContDiffAt ℝ 1 b (box B i (H z)) := by rwa [hbox]
  simpa only [hbox] using pull_cost hn (hf z hz) hb'' hC' heq

end Levi.CP2.Bundle
