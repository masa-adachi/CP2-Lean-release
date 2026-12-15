import Levi.PencilCurveExtension
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

/-!
# Holomorphic extension of a real analytic surface parameter

Expand each real multilinear coefficient in the two coordinate vectors
and make the coordinate projections complex linear. The norm is bounded
by the original norm times the number of terms, at most 2^n in order n.
Halving a positive radius of convergence thus suffices.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology
open scoped NNReal ENNReal

namespace SurfaceExtension

private def axis (b : Bool) : ℝ × ℝ := if b then (1,0) else (0,1)
private def coord (b : Bool) (x : ℝ × ℝ) : ℝ := if b then x.1 else x.2
private def proj (b : Bool) : ℂ × ℂ →L[ℂ] ℂ :=
  if b then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem norm_axis (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> simp [axis,Prod.norm_def]

private theorem norm_proj (b : Bool) : ‖proj b‖ ≤ 1 := by
  cases b
  · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
  · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ

private theorem proj_real (b : Bool) (x : ℝ × ℝ) :
    proj b (x.1,x.2) = (coord b x : ℂ) := by
  cases b <;> rfl

private theorem decompose (x : ℝ × ℝ) : ∑ b : Bool, coord b x • axis b = x := by
  ext <;> simp [Fintype.sum_bool,coord,axis]

variable (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)

private def extend : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n =>
  ∑ r : Fin n → Bool,
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p n fun i => axis (r i))).compContinuousLinearMap
      (fun i => proj (r i))

private theorem diagonal (x : ℝ × ℝ) (n : ℕ) :
    extend p n (fun _ => (x.1,x.2)) = p n (fun _ => x) := by
  have he := (p n).map_sum (α := fun _ => Bool) (fun _ b => coord b x • axis b)
  simp only [decompose] at he
  rw [he,extend,ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply,
    (p n).map_smul_univ (fun i => coord (r i) x) (fun i => axis (r i))]
  simp only [Complex.real_smul,Complex.ofReal_prod,proj_real,smul_eq_mul]

private theorem coeff_bound (n : ℕ) : ‖extend p n‖ ≤ 2 ^ n * ‖p n‖ := by
  unfold extend
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _r : Fin n → Bool, ‖p n‖ := by
      refine Finset.sum_le_sum fun r _ => ?_
      apply le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
      rw [ContinuousMultilinearMap.norm_mkPiRing]
      have h : ∏ i, ‖proj (r i)‖ ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_proj _)
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) h)
      simpa only [norm_axis,Finset.prod_const_one,mul_one] using
        (p n).le_opNorm (fun i => axis (r i))
    _ = _ := by simp [Fintype.card_fun]

private theorem positive (h : 0 < p.radius) : 0 < (extend p).radius := by
  simp only [FormalMultilinearSeries.radius,lt_iSup_iff] at h
  obtain ⟨r,C,hC,hr⟩ := h
  have hr' : 0 < r := ENNReal.coe_pos.mp hr
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (half_pos hr'))
    ((extend p).le_radius_of_bound C ?_)
  intro n
  apply le_trans (mul_le_mul_of_nonneg_right (coeff_bound p n) (by positivity))
  rw [NNReal.coe_div,NNReal.coe_ofNat,mul_comm (2 ^ n),mul_assoc,← mul_pow,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hC n

theorem extension {f : ℝ × ℝ → ℂ} (hf : HasFPowerSeriesAt f p 0) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ t : ℝ × ℝ in 𝓝 0, F (t.1,t.2) = f t := by
  obtain ⟨r,hr⟩ := hf
  have hq := (extend p).hasFPowerSeriesOnBall (positive p (hr.r_pos.trans_le hr.r_le))
  refine ⟨_,hq.analyticAt,?_⟩
  filter_upwards [hr.eventually_hasSum] with x hx
  rw [zero_add] at hx
  unfold FormalMultilinearSeries.sum
  simp_rw [diagonal]
  exact hx.tsum_eq

end SurfaceExtension

theorem real_surface_extension {f : ℝ × ℝ → ℂ} (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ t : ℝ × ℝ in 𝓝 0, F (t.1,t.2) = f t := by
  obtain ⟨p,hp⟩ := hf
  exact SurfaceExtension.extension p hp

end Levi.ConePencil
