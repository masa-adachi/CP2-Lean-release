import Levi.BundleDefs

/-!
# Transporting the leaf covector between boxes

The shear is the ratio of the two entries in the first row of a
holomorphic transition. Agreement of real derivatives along the plaque
gives the required transformation for the complex covector.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold

def complexPart (L : PlanePair →L[ℝ] ℝ) : ℂ :=
  (L (1,0) : ℂ) - Complex.I * (L (Complex.I,0) : ℂ)

theorem eta_eval (q : PlanePair → ℝ) (b : PlanePair → ℂ) (z v : PlanePair) :
    eta q b z v = complexPart (fderiv ℝ q z) * (v.1 + b z * v.2) := by
  simp [eta,complexPart,mul_add]

private theorem eval_first (L : PlanePair →L[ℝ] ℝ) (a : ℂ) :
    L (a,0) = a.re * L (1,0) + a.im * L (Complex.I,0) := by
  have he : (a,0) = a.re • ((1,0) : PlanePair) + a.im • ((Complex.I,0) : PlanePair) := by
    ext <;> simp [Complex.real_smul]
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem transport_part {L M : PlanePair →L[ℝ] ℝ} {T : PlanePair →L[ℂ] PlanePair}
    (hz : (T (1,0)).2 = 0) (ha : ∀ w : ℂ, L (w,0) = M (T (w,0))) :
    complexPart L = complexPart M * (T (1,0)).1 := by
  let a := (T (1,0)).1
  have he (w : ℂ) : L (w,0) = M (w * a,0) := by
    have hw : (w,0) = w • ((1,0) : PlanePair) := by simp
    rw [ha,hw,map_smul,show T (1,0) = (a,0) from Prod.ext rfl hz]
    simp
  rw [complexPart,complexPart,he,he,one_mul,eval_first M a,eval_first M (Complex.I * a)]
  change _ = _ * a
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem transport_one {p q : PlanePair → ℝ} {x y : PlanePair} {T : PlanePair →L[ℂ] PlanePair}
    (hz : (T (1,0)).2 = 0) (hn : (T (1,0)).1 ≠ 0)
    (ha : ∀ w : ℂ, fderiv ℝ p x (w,0) = fderiv ℝ q y (T (w,0)))
    {b : PlanePair → ℂ} (he : b x = (T (0,1)).1 / (T (1,0)).1) (v : PlanePair) :
    eta q 0 y (T v) = eta p b x v := by
  have hv : (T v).1 = v.1 * (T (1,0)).1 + v.2 * (T (0,1)).1 := by
    have heq : T v = T (v.1 • ((1,0) : PlanePair) + v.2 • ((0,1) : PlanePair)) := by simp
    rw [heq,map_add,map_smul,map_smul]
    rfl
  rw [eta_eval,eta_eval,transport_part hz ha,he,hv,Pi.zero_apply,zero_mul,add_zero]
  field_simp
  ring

variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {i l : I} {v : Vec}

theorem box_derivative (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hc : AnalyticAt ℂ (change B l i) (B.e i (point v))) (w : Vec) :
    fderiv ℝ (box B l) v w = fderiv ℂ (change B l i) (B.e i (point v))
      (fderiv ℝ (box B i) v w) := by
  have he : box B l =ᶠ[𝓝 v] change B l i ∘ box B i := by
    filter_upwards [(continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi)] with y hy
    simp only [box,change,Function.comp_apply,(B.e i).left_inv hy]
  have hd := ((analytic_box h hv hi).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hc' : DifferentiableAt ℂ (change B l i) (box B i v) := hc.differentiableAt
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun (((hc'.hasFDerivAt.restrictScalars ℝ).comp v hd).fderiv) w

end Levi.CP2.Bundle
