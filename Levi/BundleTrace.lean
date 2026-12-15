import Levi.BundleDensity
import Levi.BundleAxis
import Levi.BundleGauge

/-!
# The trace of the curvature defect

On each complex coordinate line the correction contributes minus the
squared modulus of the corresponding coefficient. Summing, the projective
weight converts this correction to the mass term of the scalar equation.
The logarithmic model contributes the constant curvature term.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox Levi.Transverse ConeMetric
open scoped ComplexConjugate ContDiff Manifold

variable {d : ℕ} {v : Vec} {r : P → ℝ}

private theorem correction_im (z : ℂ) (t : ℝ) :
    ((t : ℂ) / 2 * (z * conj (Complex.I * z) - Complex.I * z * conj z)).im =
      -(t * ‖z‖ ^ 2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [div_eq_mul_inv]
  ring

theorem trace_defect (F : Form d) (L : Vec → ℝ) (v : Vec) :
    traceDef (defect F L v) = traceDef (fun u w => dOne (dc L) v u w) -
      Real.exp (2 * L v) * weight (F.A v) := by
  simp only [traceDef,defect,beta_smul,beta_eps,Complex.add_im,correction_im,
    ← sub_eq_add_neg,Finset.sum_sub_distrib,← Finset.mul_sum,weight]

theorem potential_exp (d : ℕ) (r : P → ℝ) (hv : v ≠ 0) :
    Real.exp (2 * potential (twist d) r v) =
      Real.exp (2 * r (point v)) / weight v ^ (d+2) := by
  have he : 2 * potential (twist d) r v =
      2 * r (point v) - (↑(d+2 : ℕ) : ℝ) * Real.log (weight v) := by
    unfold potential model twist
    push_cast
    ring
  rw [he,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (weight_pos hv)]

theorem weighted_mass (F : Form d) (r : P → ℝ) (hv : v ≠ 0) :
    weight v * (Real.exp (2 * potential (twist d) r v) * weight (F.A v)) =
      mass F (point v) * Real.exp (2 * r (point v)) := by
  have hn := (weight_pos hv).ne'
  rw [potential_exp d r hv,massAt_eq F hv,massAt,pow_succ _ (d+1)]
  field_simp
  ring

private theorem lap_potential (k : ℝ) (hv : v ≠ 0) (hr : SmoothScalarAt r (point v)) :
    weight v * ∑ i : Fin 3, planarLap (potential k r ∘ axis v i) 0 =
      lap r (point v) - 4 * k := by
  have hd (i : Fin 3) : planarLap (potential k r ∘ axis v i) 0 =
      planarLap (line r v i) 0 -
        (k/2) * planarLap (fun z => Real.log (weight (axis v i z))) 0 := by
    have hw : ContDiffAt ℝ ∞ (fun z => Real.log (weight (axis v i z))) 0 :=
      ((weight_smooth _).comp _ ((axis_analytic v i 0).contDiffAt.restrict_scalars ℝ)).log
        (by simpa using (weight_pos hv).ne')
    have he : potential k r ∘ axis v i =
        fun z => line r v i z - (k/2) * Real.log (weight (axis v i z)) := by
      funext z
      simp only [Function.comp_apply,potential,model,line,neg_mul,sub_eq_add_neg,add_comm]
    rw [he,planarLap_sub (line_smooth hv hr i) (contDiffAt_const.mul hw),lap_const_mul _ hw]
  simp_rw [hd]
  rw [lapAt_eq r hv ((smooth_lift hv hr).of_le (WithTop.coe_le_coe.mpr le_top)),lapAt,
    Finset.sum_sub_distrib,← Finset.mul_sum,mul_sub,mul_left_comm (weight v) (k/2),weight_lap hv]
  ring

theorem trace_potential (F : Form d) {r : P → ℝ} {v : Vec}
    (hv : v ≠ 0) (hr : SmoothScalarAt r (point v)) :
    weight v * traceDef (defect F (potential (twist d) r) v) =
      lap r (point v) - 4 * twist d - mass F (point v) * Real.exp (2 * r (point v)) := by
  have hp : ContDiffAt ℝ ∞ (potential (twist d) r) v :=
    (model_smooth _ hv).add (smooth_lift hv hr)
  rw [trace_defect,trace_dc hp,mul_sub,weighted_mass F r hv,lap_potential _ hv hr]

end Levi.CP2.Bundle
