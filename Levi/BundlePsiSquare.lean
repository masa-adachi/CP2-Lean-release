import Levi.BundleXi

/-! # The decomposable correction and the torsion square -/
noncomputable section
namespace Levi.CP2.Bundle
open scoped ComplexConjugate

def quad (A D : Vec → Vec → ℂ) (p q r s : Vec) : ℂ :=
  A p q * D r s - A p r * D q s + A p s * D q r +
  A r s * D p q - A q s * D p r + A q r * D p s

private def pf (A : Vec → Vec → ℂ) (p q r s : Vec) : ℂ :=
  A p q * A r s - A p r * A q s + A p s * A q r

private theorem quad_correction (A : Vec → Vec → ℂ) (b : Vec → ℂ) (t : ℂ) (p q r s : Vec) :
    let B := fun x y => b x * conj (b y) - b y * conj (b x)
    let C := fun x y => A x y + t / 2 * B x y
    t * quad A B p q r s = 2 * (pf C p q r s - pf A p q r s) := by
  simp only [quad,pf]
  ring

private theorem quad_torsion (T : Vec → Vec → ℂ)
    (hT : ∀ a b, T (Complex.I • a) b = Complex.I * T a b)
    (hs : ∀ a b, T a b = -T b a) (p q : Vec) :
    quad T (fun a b => conj (T a b)) p (Complex.I • p) q (Complex.I • q) =
      ((4 * ‖T p q‖ ^ 2 : ℝ) : ℂ) := by
  have hr (a b : Vec) : T a (Complex.I • b) = Complex.I * T a b := by
    rw [hs,hT,hs b a]
    ring
  have hd (a : Vec) : T a a = 0 := CharZero.eq_neg_self_iff.mp (hs a a)
  simp only [quad,hT,hr,hd,map_zero,map_mul,Complex.conj_I,mul_zero,zero_mul]
  rw [Complex.sq_norm,Complex.ofReal_mul,← Complex.mul_conj]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem psi_square {d : ℕ} (F : Form d) {L : Vec → ℝ} {v : Vec} (p q : Vec)
    (hT : ∀ a b, torsion F L v (Complex.I • a) b = Complex.I * torsion F L v a b)
    (hs : ∀ a b, torsion F L v a b = -torsion F L v b a) :
    let A := fun a b => dOne (dc L) v a b
    let T := torsion F L v
    let B := fun a b => beta F v a * conj (beta F v b) - beta F v b * conj (beta F v a)
    let J := fun a : Vec => Complex.I • a
    ((Real.exp (2 * L v) : ℂ) * (quad A B p (J p) q (J q) +
      quad T (fun a b => conj (T a b)) p (J p) q (J q))).re =
    planeSquare A p q - planeSquare (defect F L v) p q + 4 * Real.exp (2 * L v) * ‖T p q‖ ^ 2 := by
  dsimp only
  rw [mul_add,quad_correction _ (beta F v),quad_torsion _ hT hs,← Complex.ofReal_mul]
  rw [Complex.add_re,Complex.ofReal_re,two_mul,Complex.add_re,Complex.sub_re]
  simp only [planeSquare,pf,defect]
  ring

end Levi.CP2.Bundle
