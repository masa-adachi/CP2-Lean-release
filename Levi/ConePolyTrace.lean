import Levi.ConePoly

/-!
# A Euclidean trace lowers the homogeneous degree by two

All directions here are real. Along a complex affine line we use
the two real directions 1 and I in its parameter.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse
open scoped ContDiff Manifold

def dir (u : Vec) (p : Vec → ℝ) (v : Vec) := fderiv ℝ p v u

namespace HomPoly
variable {m n : ℕ} {p : Vec → ℝ}

theorem diff (hp : HomPoly m p) : Differentiable ℝ p :=
  hp.smooth.differentiable (by simp)

theorem directional (hp : HomPoly m p) (u : Vec) (hm : m = n + 1) : HomPoly n (dir u p) := by
  induction hp generalizing n with
  | zero m =>
    have he : dir u (fun _ => 0) = fun _ => 0 := by funext v; simp [dir]
    rw [he]; exact zero n
  | const => contradiction
  | @add m p q h k ih jh =>
    have he : dir u (fun v => p v + q v) = fun v => dir u p v + dir u q v := by
      funext v
      rw [dir,fderiv_add (h.diff v) (k.diff v)]
      rfl
    rw [he]
    exact add (ih hm) (jh hm)
  | @scale m p c h ih =>
    have he : dir u (fun v => c * p v) = fun v => c * dir u p v := by
      funext v
      rw [dir,fderiv_const_mul (h.diff v)]
      rfl
    rw [he]
    exact scale c (ih hm)
  | @step m p L h ih =>
    have he : dir u (fun v => L v * p v) =
        fun v => L u * p v + L v * dir u p v := by
      funext v
      rw [dir,fderiv_mul (L.differentiableAt) (h.diff v),L.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,dir]
      ring
    rw [he]
    have hmn := Nat.succ.inj hm
    subst n
    apply add (scale _ h)
    cases m with
    | zero =>
      obtain ⟨c,hc⟩ := h.degree_zero rfl
      have he' : p = fun _ => c := funext hc
      simp [he',dir]
      exact zero 0
    | succ m => exact step _ (ih rfl)

theorem axis_dir (hp : HomPoly m p) (v : Vec) (j : Fin 3) (a z : ℂ) :
    fderiv ℝ (fun w => p (axis v j w)) z a =
    dir (a • (Pi.single j 1 : Vec)) p (axis v j z) := by
  have ha := ((axis_deriv v j z).hasFDerivAt.restrictScalars ℝ)
  have h := ((hp.diff (axis v j z)).hasFDerivAt.comp z ha).fderiv
  change fderiv ℝ (p ∘ axis v j) z a = _
  rw [h]
  simp [dir]

theorem trace (hp : HomPoly (n+2) p) :
    HomPoly n (fun v => ∑ j : Fin 3, planarLap (fun z => p (axis v j z)) 0) := by
  have hd (j : Fin 3) (a : ℂ) :
      HomPoly n (fun v => fderiv ℝ (fun w => fderiv ℝ (fun z => p (axis v j z)) w a) 0 a) := by
    let u := a • (Pi.single j 1 : Vec)
    have h₁ : HomPoly (n+1) (dir u p) := hp.directional u rfl
    have he : (fun v => fderiv ℝ (fun w => fderiv ℝ (fun z => p (axis v j z)) w a) 0 a)
        = dir u (dir u p) := by
      funext v
      simp only [hp.axis_dir v j a,show a • (Pi.single j 1 : Vec) = u from rfl,
        h₁.axis_dir v j a, axis_zero]
    rw [he]
    exact h₁.directional u rfl
  have hl (j : Fin 3) : HomPoly n (fun v => planarLap (fun z => p (axis v j z)) 0) :=
    add (hd j 1) (hd j Complex.I)
  simp only [Fin.sum_univ_three]
  exact add (add (hl 0) (hl 1)) (hl 2)

end HomPoly
end Levi.CP2.ConeMetric
