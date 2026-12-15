import Levi.CofactorIdentities
import Levi.ConeSmooth

/-!
# Smoothness of the cofactor symbol and volume coefficient

The holomorphic cofactor fields enter the real symbol through quadratic
forms. The only denominator of either coefficient is a power of the
squared norm of the lift.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Levi.Transverse.Plaque
open scoped ContDiff

variable {H : Pair → Vec} {x : Pair}

private theorem rankOne_smooth : ContDiff ℝ ∞ rankOne := by
  let a : Pair →L[ℝ] Cot Pair →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have he := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Pair)
    (F := Cot Pair →L[ℝ] ℝ) (n := ∞) a
  exact he.smulRight he

theorem symbol_smooth (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) :
    ContDiffAt ℝ ∞ (symbol H) x := by
  have hw : ContDiffAt ℝ ∞ (weight ∘ H) x :=
    (weight_smooth _).comp x (ha.contDiffAt.restrict_scalars ℝ)
  have hs : ContDiffAt ℝ ∞ (scaleW H) x := (hw.inv (weight_pos hn).ne').pow 2
  apply hs.smul
  refine ContDiffAt.sum (f := fun j y => rankC (cof H j y)) ?_
  intro j _
  have hc : AnalyticAt ℂ (fun y => Complex.I • cof H j y) x :=
    (analyticAt_const (v := Complex.I)).smul (cof_analytic ha j)
  have hr {g : Pair → Pair} (hg : AnalyticAt ℂ g x) :
      ContDiffAt ℝ ∞ (fun y => rankOne (g y)) x :=
    rankOne_smooth.contDiffAt.comp (g := rankOne) (f := g) x
      (hg.contDiffAt.restrict_scalars ℝ)
  exact (hr (cof_analytic ha j)).add (hr hc)

theorem volumeW_smooth (ha : AnalyticAt ℂ H x) (hn : H x ≠ 0) :
    ContDiffAt ℝ ∞ (volumeW H) x := by
  have hw : ContDiffAt ℝ ∞ (weight ∘ H) x :=
    (weight_smooth _).comp x (ha.contDiffAt.restrict_scalars ℝ)
  have hd : ContDiffAt ℝ ∞ (delta H) x := (delta_analytic ha).contDiffAt.restrict_scalars ℝ
  exact (hd.norm_sq ℂ).div (hw.pow 3) (pow_ne_zero _ (weight_pos hn).ne')

end Levi.CP2.ConeMetric
