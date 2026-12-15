import Levi.BundleXi
import Levi.BundlePsiSquare

/-!
# Differential of the torsion primitive

Write A = 2∂L, e = exp(2L), T = dβ + A ∧ β. We differentiate
e β̅ ∧ T and cancel the two terms containing A ∧ β̅ ∧ T. The remaining
curvature and torsion squares are evaluated on a pair of complex lines.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology
open scoped ContDiff ComplexConjugate

variable {d : ℕ} {v : Vec} {L : Vec → ℝ}

theorem beta_holomorphic (F : Form d) (v : Vec) : ContDiffAt ℂ ∞ (beta F) v := by
  refine ContDiffAt.sum (f := fun i y =>
    F.A y i • (ContinuousLinearMap.proj i : Vec →L[ℝ] ℂ)) fun i _ => ?_
  exact (F.analytic i v).contDiffAt.smul contDiffAt_const

theorem beta_smooth (F : Form d) (v : Vec) : ContDiffAt ℝ ∞ (beta F) v :=
  (beta_holomorphic F v).restrict_scalars ℝ

private theorem eval_diff {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : Vec → Vec →L[ℝ] Y} (ha : DifferentiableAt ℝ a v) (p q : Vec) :
    fderiv ℝ (fun y => a y q) v p = fderiv ℝ a v p q := by
  rw [fderiv_clm_apply ha (differentiableAt_const q)]
  simp

theorem torsion_skew (F : Form d) (L : Vec → ℝ) (v p q : Vec) :
    torsion F L v p q = - torsion F L v q p := by
  simp only [torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
  ring

theorem torsion_J (F : Form d) (L : Vec → ℝ) (v p q : Vec) :
    torsion F L v (Complex.I • p) q = Complex.I * torsion F L v p q := by
  have h := (beta_holomorphic F v).differentiableAt (by simp)
  have h₁ : fderiv ℝ (beta F) v (Complex.I • p) q = Complex.I * fderiv ℝ (beta F) v p q := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ (beta F) v (Complex.I • p) q = Complex.I * fderiv ℂ (beta F) v p q
    rw [map_smul]
    rfl
  have hr := h.restrictScalars ℝ
  have h₂ : fderiv ℝ (beta F) v q (Complex.I • p) = Complex.I * fderiv ℝ (beta F) v q p := by
    have he : (fun y => beta F y (Complex.I • p)) = fun y => Complex.I * beta F y p :=
      funext (fun y => beta_smul _ y _ _)
    have hp : DifferentiableAt ℝ (fun y => beta F y p) v := hr.clm_apply (differentiableAt_const p)
    rw [← eval_diff hr,he,fderiv_const_mul hp,ContinuousLinearMap.smul_apply,smul_eq_mul,eval_diff hr]
  simp only [torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,h₁,h₂,
    dc_smul,beta_smul]
  ring

private theorem d_smooth {a : One Vec} (ha : ContDiffAt ℝ ∞ a v) (p q : Vec) :
    ContDiffAt ℝ ∞ (fun y => dOne a y p q) v := by
  have h (r s : Vec) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ a y r s) v :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact (h p q).sub (h q p)

theorem torsion_smooth (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q : Vec) :
    ContDiffAt ℝ ∞ (fun y => torsion F L y p q) v := by
  have h (r s : Vec) : ContDiffAt ℝ ∞ (fun y => dc L y r * beta F y s) v :=
    ((dc_smooth hL).clm_apply contDiffAt_const).mul ((beta_smooth F v).clm_apply contDiffAt_const)
  exact ((d_smooth (beta_smooth F v) p q).add (h p q)).sub (h q p)

private theorem exp_smooth (hL : ContDiffAt ℝ ∞ L v) :
    ContDiffAt ℝ ∞ (fun y => (Real.exp (2 * L y) : ℂ)) v :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul hL).exp

private theorem bar_smooth (F : Form d) (v p : Vec) :
    ContDiffAt ℝ ∞ (fun y => conj (beta F y p)) v :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp v
    ((beta_smooth F v).clm_apply contDiffAt_const)

theorem psi_smooth (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q r : Vec) :
    ContDiffAt ℝ ∞ (fun y => psiTerm F L y p q r) v :=
  (exp_smooth hL).mul ((((bar_smooth F v p).mul (torsion_smooth F hL q r)).sub
    ((bar_smooth F v q).mul (torsion_smooth F hL p r))).add
    ((bar_smooth F v r).mul (torsion_smooth F hL p q)))

private def dual (F : Form d) (L : Vec → ℝ) (y p : Vec) : ℂ :=
  (Real.exp (2 * L y) : ℂ) * conj (beta F y p)

private theorem dual_diff (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p : Vec) :
    DifferentiableAt ℝ (fun y => dual F L y p) v :=
  ((exp_smooth hL).mul (bar_smooth F v p)).differentiableAt (by simp)

private theorem dual_deriv (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q : Vec) :
    fderiv ℝ (fun y => dual F L y q) v p =
      (Real.exp (2 * L v) : ℂ) * (conj (fderiv ℝ (beta F) v p q) +
        (dc L v p + conj (dc L v p)) * conj (beta F v q)) := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp v
    (((hL.differentiableAt (by simp)).hasFDerivAt.const_mul 2).exp)
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp v
    (((beta_smooth F v).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const q v))
  have hd : fderiv ℝ (fun y => dual F L y q) v = _ := (he.mul hc).fderiv
  rw [hd,dc_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,
    Function.comp_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add,
    Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,map_sub,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  ring

private theorem d_dual (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q : Vec) :
    fderiv ℝ (fun y => dual F L y q) v p - fderiv ℝ (fun y => dual F L y p) v q =
      (Real.exp (2 * L v) : ℂ) * (conj (torsion F L v p q) +
        (dc L v p * conj (beta F v q) - dc L v q * conj (beta F v p))) := by
  simp only [dual_deriv F hL,torsion,dOne,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply,map_sub,map_add,map_mul]
  ring

private theorem torsion_deriv (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q r : Vec) :
    fderiv ℝ (fun y => torsion F L y q r) v p =
      fderiv ℝ (fderiv ℝ (beta F)) v p q r - fderiv ℝ (fderiv ℝ (beta F)) v p r q +
      (dc L v q * fderiv ℝ (beta F) v p r + beta F v r * fderiv ℝ (dc L) v p q) -
      (dc L v r * fderiv ℝ (beta F) v p q + beta F v q * fderiv ℝ (dc L) v p r) := by
  have hd := ((beta_smooth F v).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (i : Vec) : DifferentiableAt ℝ (fun y => fderiv ℝ (beta F) y i) v :=
    hd.clm_apply (differentiableAt_const _)
  have hf (i j : Vec) : DifferentiableAt ℝ (fun y => fderiv ℝ (beta F) y i j) v :=
    (he i).clm_apply (differentiableAt_const _)
  have ha := (dc_smooth hL).differentiableAt (by simp)
  have hb := (beta_smooth F v).differentiableAt (by simp)
  have h₁ (i : Vec) := ha.clm_apply (differentiableAt_const i)
  have h₂ (i : Vec) := hb.clm_apply (differentiableAt_const i)
  simp only [torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
  rw [fderiv_sub (((hf q r).sub (hf r q)).add ((h₁ q).mul (h₂ r))) ((h₁ r).mul (h₂ q)),
    fderiv_add ((hf q r).sub (hf r q)) ((h₁ q).mul (h₂ r)),fderiv_sub (hf q r) (hf r q),
    fderiv_mul (h₁ q) (h₂ r),fderiv_mul (h₁ r) (h₂ q)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,eval_diff ha,eval_diff hb,eval_diff (he _),eval_diff hd]

private theorem d_torsion (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q r : Vec) :
    fderiv ℝ (fun y => torsion F L y q r) v p - fderiv ℝ (fun y => torsion F L y p r) v q +
    fderiv ℝ (fun y => torsion F L y p q) v r =
    alt (fun x => beta F v x) (fun x y => dOne (dc L) v x y) p q r -
    alt (fun x => dc L v x) (torsion F L v) p q r := by
  have hs := (beta_smooth F v).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  simp only [torsion_deriv F hL,alt,hs p q,hs p r,hs q r]
  simp only [torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply]
  ring

private def mixed (C : Vec → ℂ) (T : Vec → Vec → Vec → ℂ) (p q r s : Vec) :=
  C p * T q r s - C q * T p r s + C r * T p q s - C s * T p q r

private theorem alt_deriv {C : Vec → Vec → ℂ} {T : Vec → Vec → Vec → ℂ}
    (hc : ∀ i, DifferentiableAt ℝ (fun y => C y i) v)
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) v) (p q r s : Vec) :
    fderiv ℝ (fun y => alt (C y) (T y) q r s) v p =
      alt (fun i => fderiv ℝ (fun y => C y i) v p) (T v) q r s +
      alt (C v) (fun i j => fderiv ℝ (fun y => T y i j) v p) q r s := by
  have h (i j k : Vec) := (hc i).mul (ht j k)
  unfold alt
  rw [fderiv_add ((h q r s).sub (h r q s)) (h s q r),fderiv_sub (h q r s) (h r q s),
    fderiv_mul (hc q) (ht r s),fderiv_mul (hc r) (ht q s),fderiv_mul (hc s) (ht q r)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem dThree_alt {C : Vec → Vec → ℂ} {T : Vec → Vec → Vec → ℂ}
    (hc : ∀ i, DifferentiableAt ℝ (fun y => C y i) v)
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) v) (p q r s : Vec) :
    dThree (fun y => alt (C y) (T y)) v p q r s =
      quad (fun a b => fderiv ℝ (fun y => C y b) v a - fderiv ℝ (fun y => C y a) v b)
        (T v) p q r s -
      mixed (C v) (fun a b c => fderiv ℝ (fun y => T y b c) v a -
        fderiv ℝ (fun y => T y a c) v b + fderiv ℝ (fun y => T y a b) v c) p q r s := by
  simp only [dThree,alt_deriv hc ht,quad,mixed]
  unfold alt
  ring

private theorem cancel_connection (A B : Vec → ℂ) (D T : Vec → Vec → ℂ)
    (e : ℂ) (p q r s : Vec) :
    quad (fun a b => e * (conj (T a b) + (A a * conj (B b) - A b * conj (B a))))
      T p q r s -
    mixed (fun a => e * conj (B a)) (fun a b c => alt B D a b c - alt A T a b c) p q r s =
    e * (quad D (fun a b => B a * conj (B b) - B b * conj (B a)) p q r s +
      quad T (fun a b => conj (T a b)) p q r s) := by
  simp only [quad,mixed,alt]
  ring

theorem psi_exterior (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q r s : Vec) :
    dThree (psiTerm F L) v p q r s = (Real.exp (2 * L v) : ℂ) *
      (quad (fun a b => dOne (dc L) v a b)
        (fun a b => beta F v a * conj (beta F v b) - beta F v b * conj (beta F v a)) p q r s +
       quad (torsion F L v) (fun a b => conj (torsion F L v a b)) p q r s) := by
  have he : psiTerm F L = fun y => alt (dual F L y) (torsion F L y) := by
    funext y i j k
    simp only [psiTerm,alt,dual]
    ring
  have ht (i j : Vec) := (torsion_smooth F hL i j).differentiableAt (by simp)
  rw [he,dThree_alt (dual_diff F hL) ht]
  simp only [d_dual F hL,d_torsion F hL]
  exact cancel_connection (fun a => dc L v a) (fun a => beta F v a)
    (fun a b => dOne (dc L) v a b) (torsion F L v) _ _ _ _ _

theorem psi_derivative (F : Form d) (hL : ContDiffAt ℝ ∞ L v) (p q : Vec) :
    (dThree (psiTerm F L) v p (Complex.I • p) q (Complex.I • q)).re =
      planeSquare (fun u w => dOne (dc L) v u w) p q - planeSquare (defect F L v) p q +
      4 * Real.exp (2 * L v) * ‖torsion F L v p q‖ ^ 2 := by
  rw [psi_exterior F hL]
  exact psi_square F p q (torsion_J F L v) (torsion_skew F L v)

end Levi.CP2.Bundle
