import Levi.JNear

/-!
# Extending a vector in the kernel of a projective form

A fixed nonzero coordinate of the conormal at the base point suffices.
Only this constant is inverted, so the extension remains smooth at
zeros of the form.
-/

noncomputable section
namespace Levi.CP2.Jouanolou

theorem kernel_field {d : ℕ} {F : Form d} {x w : Vec} (hr : F.A x ≠ 0)
    (hw : (∑ j, F.A x j * w j) = 0) :
    ∃ V : Vec → Vec, ContDiff ℝ 1 V ∧ V x = w ∧ ∀ y, (∑ j, F.A y j * V y j) = 0 := by
  obtain ⟨i,hi⟩ := nonzero_coord hr
  let f := fun y : Vec => ∑ j, F.A y j * w j
  let V := fun y : Vec => (F.A x i)⁻¹ • (F.A y i • w - f y • (Pi.single i 1 : Vec))
  refine ⟨V,?_,?_,?_⟩
  · have ha (j : Fin 3) : ContDiff ℝ 1 (fun y => F.A y j) :=
      contDiff_iff_contDiffAt.mpr (fun y => (F.analytic j y).contDiffAt.restrict_scalars ℝ)
    have hf : ContDiff ℝ 1 f := ContDiff.sum (fun j _ => (ha j).mul contDiff_const)
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ 1 (fun y => (F.A x i)⁻¹ * (F.A y i * w j - f y * (Pi.single i 1 : Vec) j))
    exact contDiff_const.mul (((ha i).mul contDiff_const).sub (hf.mul contDiff_const))
  · have hx : f x = 0 := hw
    simp only [V,hx,zero_smul,sub_zero,smul_smul,inv_mul_cancel₀ hi,one_smul]
  · intro y
    simp only [V, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      _ = (F.A x i)⁻¹ * (F.A y i * (∑ j, F.A y j * w j) -
          f y * (∑ j, F.A y j * (Pi.single i 1 : Vec) j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by simp [Pi.single_apply, f, mul_comm]

end Levi.CP2.Jouanolou
