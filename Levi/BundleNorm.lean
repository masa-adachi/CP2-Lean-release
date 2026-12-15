import Levi.BundleDefs
import Levi.BundlePull

/-!
# Projective norms for a one-form and its exterior derivative

The sup norm on the cone is used throughout. Its homogeneity suffices
for equality under a change of representative. Exterior differentiation
preserves the pullback law under complex scalar multiplication.
-/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric Set Filter Topology
open scoped ContDiff

variable {K : Set P} {a : One Vec} {v : Vec} {c : ℂ}

private theorem norm_scale {L N : Cov Vec} (hc : c ≠ 0)
    (h : ∀ u, N (c • u) = L u) : ‖L‖ = ‖c‖ * ‖N‖ := by
  have bound (s : ℂ) (T U : Cov Vec) (he : ∀ u, U (s • u) = T u) :
      ‖T‖ ≤ ‖s‖ * ‖U‖ := by
    apply T.opNorm_le_bound (by positivity)
    intro u
    rw [← he]
    exact (U.le_opNorm _).trans_eq (by rw [norm_smul]; ring)
  apply le_antisymm (bound c L N h)
  have hi := bound c⁻¹ N L (fun u => by rw [← h,smul_inv_smul₀ hc])
  apply (mul_le_mul_of_nonneg_left hi (norm_nonneg c)).trans_eq
  rw [← mul_assoc,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),one_mul]

private theorem norm_scale₂ {L N : Vec →L[ℝ] Vec →L[ℝ] ℂ} (hc : c ≠ 0)
    (h : ∀ u w, N (c • u) (c • w) = L u w) : ‖L‖ = ‖c‖^2 * ‖N‖ := by
  have bound (s : ℂ) (T U : Vec →L[ℝ] Vec →L[ℝ] ℂ)
      (he : ∀ u w, U (s • u) (s • w) = T u w) : ‖T‖ ≤ ‖s‖^2 * ‖U‖ := by
    apply T.opNorm_le_bound₂ (by positivity)
    intro u w
    rw [← he]
    exact (U.le_opNorm₂ _ _).trans_eq (by rw [norm_smul,norm_smul]; ring)
  apply le_antisymm (bound c L N h)
  have hi := bound c⁻¹ N L (fun u w => by rw [← h,smul_inv_smul₀ hc,smul_inv_smul₀ hc])
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg ‖c‖)).trans_eq
  rw [← mul_assoc,← mul_pow,norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),one_pow,one_mul]

theorem dOne_smul (hc : IsClosed K) (ha : Equivariant K a) (hs : SmoothOff K a)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) (hn : c ≠ 0) (u w : Vec) :
    dOne a (c • v) (c • u) (c • w) = dOne a v u w := by
  let L : Vec →L[ℝ] Vec := (c • ContinuousLinearMap.id ℂ Vec).restrictScalars ℝ
  have hp : point (c • v) = point v := by
    rw [point_eq (smul_ne_zero hn hv),point_eq hv]
    exact ((mk_eq_iff hv (smul_ne_zero hn hv)).mpr ⟨c,hn,rfl⟩).symm
  have he : pull L a =ᶠ[𝓝 v] a := by
    filter_upwards [isOpen_ne.mem_nhds hv,
      (continuousAt_point hv).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with z hz hz'
    rw [pull, L.fderiv]
    exact ContinuousLinearMap.ext (ha z hz hz' c hn)
  have hf : DifferentiableAt ℝ a (L v) :=
    (hs _ (smul_ne_zero hn hv) (by rwa [hp])).differentiableAt (by simp)
  have hh := dOne_pull (f := L) (L.contDiff.contDiffAt) hf u w
  rw [dOne_germ he,L.fderiv] at hh
  exact hh.symm

theorem size_eq (ha : Equivariant K a) (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    size a (point v) = Real.sqrt (weight v) * ‖a v‖ := by
  obtain ⟨s,hn,he⟩ := liftP_smul hv
  rw [size,he,weight_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
      norm_scale hn (ha v hv hx s hn)]
  ring

theorem dSize_eq (hc : IsClosed K) (ha : Equivariant K a) (hs : SmoothOff K a)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    dSize a (point v) = weight v * ‖dOne a v‖ := by
  obtain ⟨s,hn,he⟩ := liftP_smul hv
  rw [dSize,he,weight_smul,norm_scale₂ hn (dOne_smul hc ha hs hv hx hn)]
  ring

private theorem norm_one_cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : One X} {x : X} (hb : ContDiffAt ℝ ∞ b x) :
    ContinuousAt (fun z => ‖b z‖) x := hb.continuousAt.norm

private theorem by_descent {g : P → ℝ} {f : Vec → ℝ} (hc : IsClosed K)
    (heq : ∀ v : Vec, v ≠ 0 → point v ∈ Kᶜ → g (point v) = f v)
    (hcont : ∀ v : Vec, v ≠ 0 → point v ∈ Kᶜ → ContinuousAt f v) :
    ContinuousOn g Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply descend_cont
  intro w hw he
  subst x
  apply (hcont w hw hx).congr
  filter_upwards [isOpen_ne.mem_nhds hw,
    (continuousAt_point hw).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with z hz hz'
  exact (heq z hz hz').symm

theorem size_cont (hc : IsClosed K) (ha : Equivariant K a) (hs : SmoothOff K a) :
    ContinuousOn (size a) Kᶜ :=
  by_descent (f := fun w => Real.sqrt (weight w) * ‖a w‖) hc (fun _ => size_eq ha)
    (fun w hw hx => (weight_smooth w).continuousAt.sqrt.mul
      (norm_one_cont (X := Vec) (b := a) (x := w) (hs w hw hx)))

private theorem dOne_cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : One X} {x : X} (hb : ContDiffAt ℝ ∞ b x) : ContinuousAt (fun z => ‖dOne b z‖) x := by
  have hd := (hb.fderiv_right (m := ∞) (by simp)).continuousAt
  have he : ContinuousAt (dOne b) x := hd.sub ((ContinuousLinearMap.flipₗᵢ ℝ X X ℂ).continuous.continuousAt.comp hd)
  exact continuous_norm.continuousAt.comp (f := dOne b) (x := x) he

theorem dSize_cont (hc : IsClosed K) (ha : Equivariant K a) (hs : SmoothOff K a) :
    ContinuousOn (dSize a) Kᶜ :=
  by_descent (f := fun w => weight w * ‖dOne a w‖) hc (fun _ => dSize_eq hc ha hs)
    (fun w hw hx => (weight_smooth w).continuousAt.mul
      (dOne_cont (X := Vec) (b := a) (x := w) (hs w hw hx)))

end Levi.CP2.Bundle
