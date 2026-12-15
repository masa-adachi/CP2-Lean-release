import Levi.BundleXi

/-! # Contracting a horizontal top form in affine projective coordinates -/
noncomputable section
namespace Levi.CP2.Bundle
open ConeMetric

structure TopAlt (T : Vec → Vec → Vec → Vec → ℂ) : Prop where
  add : ∀ a a' b c d, T (a+a') b c d = T a b c d + T a' b c d
  smul : ∀ (r : ℝ) a b c d, T (r • a) b c d = (r:ℂ) * T a b c d
  swap12 : ∀ a b c d, T a b c d = -T b a c d
  swap23 : ∀ a b c d, T a b c d = -T a c b d
  swap34 : ∀ a b c d, T a b c d = -T a b d c

namespace TopAlt

variable {T : Vec → Vec → Vec → Vec → ℂ} (ht : TopAlt T)

include ht

theorem pairs (a b c d : Vec) : T a b c d = T c d a b := by
  rw [ht.swap23,ht.swap12 a c,ht.swap34 c a,ht.swap23 c a,neg_neg,neg_neg]

theorem repeat12 (a b c : Vec) : T a a b c = 0 :=
  CharZero.eq_neg_self_iff.mp (ht.swap12 _ _ _ _)

theorem add2 (a b b' c d : Vec) : T a (b+b') c d = T a b c d + T a b' c d := by
  rw [ht.swap12,ht.add,ht.swap12 b a,ht.swap12 b' a]
  ring

theorem smul2 (r : ℝ) (a b c d : Vec) : T a (r • b) c d = (r : ℂ) * T a b c d := by
  rw [ht.swap12,ht.smul,ht.swap12 b a]
  ring

theorem scale (r : ℂ) (a b c : Vec) :
    T (r • a) (Complex.I • r • a) b c =
      (↑(‖r‖^2) : ℂ) * T a (Complex.I • a) b c := by
  have expand (t : ℂ) : t • a = t.re • a + t.im • (Complex.I • a) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • a) (Complex.re_add_im t).symm
  rw [← mul_smul,expand r,expand (Complex.I*r),Complex.I_mul_re,Complex.I_mul_im]
  simp only [ht.add,ht.add2,ht.smul,ht.smul2,ht.repeat12,
    ht.swap12 (Complex.I • a) a,Complex.sq_norm,Complex.normSq_apply]
  push_cast
  ring

private theorem kill (r : ℂ) (a b : Vec) :
    T (r • b) a b (Complex.I • b) = 0 := by
  have he : r • b = r.re • b + r.im • (Complex.I • b) := by
    simpa only [add_smul,mul_smul,Complex.coe_smul] using
      congrArg (fun z : ℂ => z • b) (Complex.re_add_im r).symm
  rw [he,ht.add,ht.smul,ht.smul,ht.swap23 b a b,ht.repeat12,
    ht.swap34 (Complex.I • b) a b,ht.swap23 (Complex.I • b) a,ht.repeat12]
  simp

private theorem shift {v a b c : Vec} {x y : ℂ}
    (hr : ∀ (r : ℂ) w u t, T (r • v) w u t = 0)
    (hv : v = a + x • b + y • c) :
    T a (Complex.I • a) b (Complex.I • b) =
      (↑(‖y‖^2) : ℂ) * T c (Complex.I • c) b (Complex.I • b) := by
  have h (r : ℂ) (w : Vec) : T (r • a) w b (Complex.I • b) =
      -T (r • y • c) w b (Complex.I • b) := by
    have h0 := hr r w b (Complex.I • b)
    rw [hv,smul_add,smul_add,ht.add,ht.add,← mul_smul r x,ht.kill,add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h1 := h 1 (Complex.I • a)
  simp only [one_smul] at h1
  rw [h1,ht.swap12 (y • c) (Complex.I • a),h Complex.I,
    ht.swap12 (Complex.I • y • c) (y • c),neg_neg,neg_neg,ht.scale]

end TopAlt

private theorem cyclic_sum {X : Type} [AddCommMonoid X] (m : Fin 3) (f : Fin 3 → X) :
    ∑ i, f i = f m + f (m+1) + f (m+2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft m) f,Fin.sum_univ_three]
  simp

theorem contract_chart {v : Vec} (hv : v ≠ 0) (T : Vec → Vec → Vec → Vec → ℂ)
    (ht : TopAlt T) (hr : ∀ (c : ℂ) a b d, T (c • v) a b d = 0)
    (m : Fin 3) (hm : v m = 1) :
    contract v T * chartDensity (chart m (point v)) = (sample T (m+1) (m+2)).re := by
  let i := m+1
  let j := m+2
  have he : v = eps m + v i • eps i + v j • eps j := by
    have hs : ∑ k, v k • eps k = v := by
      funext l
      simp [Finset.sum_apply,eps,Pi.single_apply]
    rw [cyclic_sum m,hm,one_smul] at hs
    exact hs.symm
  have he' : v = eps m + v j • eps j + v i • eps i := he.trans (add_right_comm _ _ _)
  have hd (k : Fin 3) : sample T k k = 0 := by
    rw [sample,ht.swap23,ht.repeat12,neg_zero]
  have hs (k l : Fin 3) : sample T k l = sample T l k := ht.pairs _ _ _ _
  have hi : sample T m i = (↑(‖v j‖^2) : ℂ) * sample T i j := by
    rw [hs i j]
    exact ht.shift hr he
  have hj : sample T m j = (↑(‖v i‖^2) : ℂ) * sample T i j := ht.shift hr he'
  have hw : weight v = 1 + ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
    rw [weight,cyclic_sum m,hm,norm_one,one_pow]
  have hsum : ∑ k, ∑ l, (sample T k l).re = 2 * weight v * (sample T i j).re := by
    simp only [cyclic_sum m,hd,Complex.zero_re]
    rw [hs i m,hs j m,hs j i,hi,hj,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hw]
    ring
  have hc : chartDensity (chart m (point v)) = (weight v ^ 3)⁻¹ := by
    rw [point_eq hv,chart_mk m hv,hm,div_one,div_one,chartDensity,hw]
  have hn := (weight_pos hv).ne'
  rw [contract,hsum,hc]
  change weight v ^ 2 / 2 * (2 * weight v * (sample T i j).re) * (weight v ^ 3)⁻¹ =
    (sample T i j).re
  field_simp
  ring

end Levi.CP2.Bundle
