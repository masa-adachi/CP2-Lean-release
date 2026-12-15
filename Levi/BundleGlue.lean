import Levi.BundleTransition
import Levi.BundleOverlap

/-!
# Gluing leaf covectors by averaging splittings

At a point where the partition sums to one, the averaged one-form
has the same horizontal restriction in every flow box. Its transverse
coefficient is the averaged shear, independent of the potential.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox ConeMetric
open scoped ContDiff Manifold
variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {i l : I} {v : Vec} {x : P}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {K : Set P}

def Leafwise (B : Boxes P I) (q : I → PlanePair → ℝ) (x : P) : Prop :=
  ∀ i l, x ∈ (B.e i).source → x ∈ (B.e l).source → ∀ w : ℂ,
    fderiv ℝ (q i) (B.e i x) (w,0) =
      fderiv ℝ (q l) (B.e l x) (fderiv ℂ (change B l i) (B.e i x) (w,0))

theorem transport_pull (h : Presents F B) {q : I → PlanePair → ℝ} (hv : v ≠ 0)
    (hi : point v ∈ (B.e i).source) (hl : point v ∈ (B.e l).source)
    (ha : Leafwise B q (point v)) :
    pull (box B l) (eta (q l) 0) v = pull (box B i) (eta (q i) (shear B l i)) v := by
  obtain ⟨hc,hz,hn,_⟩ := change_info h hi hl
  ext w : 1
  change eta (q l) 0 (B.e l (point v)) (fderiv ℝ (box B l) v w) = _
  rw [box_derivative h hv hi hc w]
  exact transport_one hz hn (ha i l hi hl) (b := shear B l i) rfl _

theorem combine_eq (h : Presents F B) (A : BoxPartition B K j χ) {q : I → PlanePair → ℝ}
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hs : ∑ l, χ l (point v) = 1) (ha : Leafwise B q (point v)) :
    combine B j χ q v = pull (box B i) (eta (q i) (blend B j χ i)) v := by
  have he (l : Fin n) :
      χ l (point v) • pull (box B (j l)) (eta (q (j l)) 0) v =
      χ l (point v) • pull (box B i) (eta (q i) (shear B (j l) i)) v := by
    by_cases hz : χ l (point v) = 0
    · ext w : 1; simp [hz,Complex.real_smul]
    have hl := A.sub l (subset_tsupport (χ l) hz)
    rw [transport_pull h hv hi hl ha]
  have hs' : ∑ l, (χ l (point v) : ℂ) = 1 := by exact_mod_cast hs
  rw [combine]
  simp_rw [he]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Complex.real_smul,pull,ContinuousLinearMap.comp_apply,eta_eval,blend,box,Function.comp_apply,
    (B.e i).left_inv hi]
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => lhs; rw [← one_mul (complexPart _ * _),← hs',Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

end Levi.CP2.Bundle
