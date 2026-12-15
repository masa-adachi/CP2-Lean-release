import Levi.BundleCost
import Levi.BundleTorsion
import Levi.BundleSolution

/-! # Controlling the true curvature defect and density near K -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

open scoped ComplexConjugate

theorem defect_sq_zero {L : Vec → ℝ} {a : One Vec}
    (hL : ContDiffAt ℝ ∞ L v) (ha : ContDiffAt ℝ ∞ a v)
    (hs : ∃ R : Vec → ℂ, ∀ p q : Vec,
      dOne (dc L - a) v p q = R p * beta F v q - R q * beta F v p) (p q : Vec) :
    planeSquare (fun s t => defect F L v s t - dOne a v s t) p q = 0 := by
  obtain ⟨R,hR⟩ := hs
  let c := (Real.exp (2 * L v) : ℂ) / 2
  let M := fun s => R s - c * conj (beta F v s)
  have he (s t : Vec) : defect F L v s t - dOne a v s t =
      M s * beta F v t - M t * beta F v s := by
    have h := hR s t
    rw [dOne_sub ((dc_smooth hL).differentiableAt (by simp)) (ha.differentiableAt (by simp)),
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply] at h
    unfold defect M c
    rw [add_sub_right_comm,h]
    ring
  have hz (s t y z : Vec) :
      let D := fun s t => M s * beta F v t - M t * beta F v s
      D s t * D y z - D s y * D t z + D s z * D t y = 0 := by dsimp; ring
  simp only [planeSquare,he,hz p (Complex.I • p) q (Complex.I • q),Complex.zero_re,mul_zero]

theorem pot_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    ContDiffAt ℝ ∞ (potential (twist d) (correctedLog h K j χ u)) v :=
  (model_smooth _ hv).add (smooth_lift hv (correctedLog_smooth h hk A hu hx))

theorem defect_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, ∀ v : Vec, v ≠ 0 → point v = y →
      let H := defect F (potential (twist d) (correctedLog h K j χ u)) v
      ∑ i : Fin 3, ∑ l : Fin 3, (‖H (eps i) (eps l)‖^2 +
        ‖H (eps i) (Complex.I • eps l)‖^2) ≤ 10000 * ‖dOne (liftedEta h K j χ u) v‖ ^ 2 := by
  filter_upwards [star_near h hk A hu,show ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, y ∈ Kᶜ from
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hy => hy)] with y hs hy v hv he
  subst y
  have hL := pot_smooth h hk A hu hv hy
  exact energy_control F hL (trace_corrected h hk A hu hv hy)
    (defect_sq_zero hL (lifted_smooth h hk A hu v hv hy) (hs v hv rfl))

def liftCost (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (u : P → ℝ) (x : P) : ℝ :=
  let a := liftedEta h K j χ u
  (1 + (initial h hk A).E x) * size a x ^ 2 + dSize a x ^ 2

theorem liftCost_nn (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (u : P → ℝ) (hx : x ∈ Kᶜ) : 0 ≤ liftCost h hk A u x := by
  have he := (initial h hk A).nonneg x hx
  simp only [liftCost]
  positivity

theorem density_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, |density F (correctedLog h K j χ u) y| ≤
      C * liftCost h hk A u y := by
  obtain ⟨M,hM⟩ := hu.2.1
  refine ⟨10000 * (1 + Real.exp (2*M)),?_⟩
  filter_upwards [defect_near h hk A hu,torsion_near h hk A hu,
    show ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, y ∈ Kᶜ from
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hy => hy)] with x he ht hx
  have hv := liftP_ne x
  have hy : point (liftP x) ∈ Kᶜ := by rwa [point_liftP]
  have hc := cost_control F (pot_smooth h hk A hu hv hy) (trace_corrected h hk A hu hv hy)
    (a := liftedEta h K j χ u) (he _ hv (point_liftP _)) (ht _ hv (point_liftP _))
  rw [corrected_mass h hk A u hv,point_liftP] at hc
  have hb : Real.exp (2 * u x) ≤ Real.exp (2*M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) (by norm_num))
  have hn := (initial h hk A).nonneg x hx
  let a := liftedEta h K j χ u
  apply hc.trans
  rw [mul_assoc (10000:ℝ) (1 + _)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  change dSize a x ^ 2 + (initial h hk A).E x * Real.exp (2 * u x) * size a x ^ 2 ≤
    (1 + Real.exp (2*M)) * ((1 + (initial h hk A).E x) * size a x ^ 2 + dSize a x ^ 2)
  rw [add_comm _ (_ * size a x ^ 2),mul_add (1 + Real.exp _),← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hb hn).trans (by nlinarith [Real.exp_pos (2*M)])) (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (Real.exp_pos _).le))

end Levi.CP2.Bundle
