import Levi.BundleXi
import Levi.BundlePairing

/-!
# Exterior derivative of the combined primitive

The exterior derivative of a ∧ db gives da ∧ db on every smooth germ.
The two pairs in the primitive then give differences of curvature squares.
Their common intermediate square cancels before the torsion term enters.
-/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ContDiff

variable {a b : One Vec} {v : Vec} {d : ℕ} {L : Vec → ℝ}

private theorem eval_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Vec → Vec →L[ℝ] Y} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (u v : Vec) :
    fderiv ℝ (fun y => f y u) x v = fderiv ℝ f x v u := by
  rw [(hf.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]

private def term (a b : One Vec) (u v w x : Vec) :=
  a x u * dOne b x v w

private theorem term_smooth {x : Vec} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (u v w : Vec) : ContDiffAt ℝ ∞ (term a b u v w) x := by
  have hd (i j : Vec) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ b y i j) x :=
    ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact (ha.clm_apply (contDiffAt_const (c := u))).mul ((hd v w).sub (hd w v))

private theorem term_deriv {x : Vec} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (u v w t : Vec) :
    fderiv ℝ (term a b u v w) x t =
      fderiv ℝ a x t u * dOne b x v w + a x u *
        (fderiv ℝ (fderiv ℝ b) x t v w - fderiv ℝ (fderiv ℝ b) x t w v) := by
  have hd := (hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (i : Vec) : DifferentiableAt ℝ (fun y => fderiv ℝ b y i) x :=
    hd.clm_apply (differentiableAt_const _)
  have hf (i j : Vec) : DifferentiableAt ℝ (fun y => fderiv ℝ b y i j) x :=
    (he i).clm_apply (differentiableAt_const _)
  have hg := ha.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (fun y => a y u) x := hg.clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun y => a y u * (fderiv ℝ b y v w - fderiv ℝ b y w v)) x t = _
  rw [fderiv_mul hu ((hf v w).sub (hf w v)),fderiv_sub (hf v w) (hf w v)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,eval_deriv hg,eval_deriv (he _),eval_deriv hd,
    dOne,ContinuousLinearMap.flip_apply]
  ring

theorem cs_smooth (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (p q r : Vec) : ContDiffAt ℝ ∞ (fun y => cs a b y p q r) v :=
  ((term_smooth ha hb p q r).sub (term_smooth ha hb q p r)).add (term_smooth ha hb r p q)

private theorem cs_expand (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (t p q r : Vec) :
    fderiv ℝ (fun y => cs a b y p q r) v t = fderiv ℝ (term a b p q r) v t -
      fderiv ℝ (term a b q p r) v t + fderiv ℝ (term a b r p q) v t := by
  have h (i j k : Vec) := (term_smooth ha hb i j k).differentiableAt (by simp)
  change fderiv ℝ (fun y => term a b p q r y - term a b q p r y + term a b r p q y) v t = _
  rw [fderiv_add ((h p q r).sub (h q p r)) (h r p q),fderiv_sub (h p q r) (h q p r)]
  rfl

theorem dThree_cs (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (p q r s : Vec) :
    dThree (cs a b) v p q r s = wedge (dOne a v) (dOne b v) p q r s := by
  have hs := hb.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  simp only [dThree,wedge,cs_expand ha hb,term_deriv ha hb,dOne,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
    hs p q,hs p r,hs p s,hs q r,hs q s,hs r s]
  ring

private theorem trans_pair (A B C : Two Vec) (h : C = A - B) (p q r s : Vec) :
    wedge C A p q r s + wedge C B p q r s =
      wedge A A p q r s - wedge B B p q r s := by
  simp only [h,wedge,ContinuousLinearMap.sub_apply]
  ring

private theorem self_wedge (A : Two Vec) (p q : Vec) :
    -(wedge A A p (Complex.I • p) q (Complex.I • q)).re =
      planeSquare (fun u w => A u w) p q := by
  simp only [wedge,planeSquare,Complex.add_re,Complex.sub_re,Complex.mul_re]
  ring

private theorem dThree_linear {X Y Z W H : Vec → Vec → Vec → Vec → ℂ}
    (hx : ∀ i j k, ContDiffAt ℝ ∞ (fun y => X y i j k) v)
    (hy : ∀ i j k, ContDiffAt ℝ ∞ (fun y => Y y i j k) v)
    (hz : ∀ i j k, ContDiffAt ℝ ∞ (fun y => Z y i j k) v)
    (hw : ∀ i j k, ContDiffAt ℝ ∞ (fun y => W y i j k) v)
    (hh : ∀ i j k, ContDiffAt ℝ ∞ (fun y => H y i j k) v) (p q r s : Vec) :
    dThree (fun y i j k => -(X y i j k + Y y i j k) -
      (Z y i j k + W y i j k) - H y i j k) v p q r s =
    -(dThree X v p q r s + dThree Y v p q r s) -
      (dThree Z v p q r s + dThree W v p q r s) - dThree H v p q r s := by
  have he (i j k : Vec) : fderiv ℝ (fun y => -(X y i j k + Y y i j k) -
      (Z y i j k + W y i j k) - H y i j k) v =
      -(fderiv ℝ (fun y => X y i j k) v + fderiv ℝ (fun y => Y y i j k) v) -
      (fderiv ℝ (fun y => Z y i j k) v + fderiv ℝ (fun y => W y i j k) v) -
      fderiv ℝ (fun y => H y i j k) v := by
    have hu := (hx i j k).differentiableAt (by simp)
    have ht := (hy i j k).differentiableAt (by simp)
    have ha := (hz i j k).differentiableAt (by simp)
    have hb := (hw i j k).differentiableAt (by simp)
    have hc := (hh i j k).differentiableAt (by simp)
    rw [fderiv_sub ((hu.add ht).neg.sub (ha.add hb)) hc,
      fderiv_sub (hu.add ht).neg (ha.add hb),fderiv_neg,fderiv_add hu ht,fderiv_add ha hb]
  simp only [dThree,he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply]
  ring

theorem xi_smooth (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (hψ : ∀ p q r, ContDiffAt ℝ ∞ (fun y => psiTerm F L y p q r) v)
    (p q r : Vec) : ContDiffAt ℝ ∞ (fun y => xi F L a b y p q r) v := by
  have hA := dc_smooth hL
  have hS : ContDiffAt ℝ ∞ (dc L - a) v := hA.sub ha
  have hB : ContDiffAt ℝ ∞ (dc L - a - b) v := hS.sub hb
  simp only [xi,neg_one_mul]
  exact ((((cs_smooth ha hA p q r).add (cs_smooth ha hS p q r)).neg).sub
    ((cs_smooth hB hS p q r).add (cs_smooth hB hb p q r))).sub (hψ p q r)

theorem dThree_xi (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (hψ : ∀ p q r, ContDiffAt ℝ ∞ (fun y => psiTerm F L y p q r) v)
    (p q r s : Vec) :
    dThree (xi F L a b) v p q r s =
      -wedge (dOne (dc L) v) (dOne (dc L) v) p q r s +
       wedge (dOne b v) (dOne b v) p q r s - dThree (psiTerm F L) v p q r s := by
  have hA := dc_smooth hL
  have hS : ContDiffAt ℝ ∞ (dc L - a) v := hA.sub ha
  have hB : ContDiffAt ℝ ∞ (dc L - a - b) v := hS.sub hb
  have he : dOne a v = dOne (dc L) v - dOne (dc L - a) v := by
    rw [dOne_sub (hA.differentiableAt (by simp)) (ha.differentiableAt (by simp))]
    exact (sub_sub_cancel (dOne (dc L) v) (dOne a v)).symm
  have hf := dOne_sub (hS.differentiableAt (by simp)) (hb.differentiableAt (by simp))
  unfold xi
  simp only [neg_one_mul]
  refine Eq.trans (dThree_linear (cs_smooth ha hA) (cs_smooth ha hS)
    (cs_smooth hB hS) (cs_smooth hB hb) hψ p q r s) ?_
  rw [dThree_cs ha hA,dThree_cs ha hS,dThree_cs hB hS,dThree_cs hB hb,
    trans_pair _ _ _ he,trans_pair _ _ _ hf]
  ring

theorem xi_derivative (F : Form d) (hL : ContDiffAt ℝ ∞ L v)
    (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v)
    (hψ : ∀ p q r, ContDiffAt ℝ ∞ (fun y => psiTerm F L y p q r) v)
    (p q : Vec) :
    (dThree (xi F L a b) v p (Complex.I • p) q (Complex.I • q)).re =
      planeSquare (fun u w => dOne (dc L) v u w) p q -
      planeSquare (fun u w => dOne b v u w) p q -
      (dThree (psiTerm F L) v p (Complex.I • p) q (Complex.I • q)).re := by
  rw [dThree_xi F hL ha hb hψ,Complex.sub_re,Complex.add_re,Complex.neg_re,
    ← self_wedge,← self_wedge,sub_neg_eq_add]

end Levi.CP2.Bundle
