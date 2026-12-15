import Levi.FSDivergence

/-!
# The Fubini–Study symbol in a standard affine chart

The affine lift has determinant one, so the cofactor volume coefficient
is exactly the density of projective volume in this chart.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Levi.Transverse.Plaque
open scoped ContDiff

theorem affine_lift (i : Fin 3) : LiftOn (chart i) univ (rep i) :=
  ⟨isOpen_univ,Subset.rfl,fun z _ =>
    ⟨rep_analytic i z,rep_ne i z,point_eq (rep_ne i z)⟩⟩

theorem rep_fderiv (i : Fin 3) (z w : Pair) (k : Fin 3) :
    fderiv ℂ (rep i) z w k = if k = i then 0 else if k = i+1 then w.1 else w.2 := by
  have hc : fderiv ℂ (fun y => rep i y k) z w = fderiv ℂ (rep i) z w k :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).hasFDerivAt.comp z
      (rep_analytic i z).differentiableAt.hasFDerivAt).fderiv) w
  rw [← hc]
  by_cases h : k = i
  · simp [rep,h]
  by_cases h' : k = i+1
  · simp only [rep,if_neg h,if_pos h']
    rw [hasFDerivAt_fst.fderiv]
    rfl
  · simp only [rep,if_neg h,if_neg h']
    rw [hasFDerivAt_snd.fderiv]
    rfl

theorem delta_rep (i : Fin 3) (z : Pair) : delta (rep i) z = 1 := by
  fin_cases i <;>
    simp (config := { decide := true }) [delta,det3,colX,colY,rep_fderiv,rep]

theorem weight_rep (i : Fin 3) (z : Pair) : weight (rep i z) = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [weight,← Equiv.sum_comp (Equiv.addLeft i) (fun k => ‖rep i z k‖ ^ 2),
    Fin.sum_univ_three]
  simp

theorem volumeW_rep (i : Fin 3) (z : Pair) : volumeW (rep i) z = chartDensity z := by
  simp only [volumeW,delta_rep,norm_one,one_pow,weight_rep,one_div,chartDensity]

theorem affine_symbol_smooth (i : Fin 3) : ContDiff ℝ 1 (symbol (rep i)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (symbol_smooth (rep_analytic i z) (rep_ne i z)).of_le (by simp)

theorem affine_pull (i : Fin 3) {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x) :
    ContDiff ℝ ∞ (f ∘ (chart i).symm) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hs := smooth_lift (rep_ne i z) (hf _)
  apply (hs.comp z ((rep_analytic i z).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun w => congrArg f (point_eq (rep_ne i w)).symm)

theorem affine_div (i : Fin 3) {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x) (z : Pair) :
    divFlux pairBasis (symbol (rep i)) (f ∘ (chart i).symm) z =
      chartDensity z * lap f ((chart i).symm z) := by
  have L := affine_lift i
  have ha := rep_analytic i z
  have hn := rep_ne i z
  have he : point (rep i z) = (chart i).symm z := point_eq hn
  have hchart : AnalyticAt ℂ (chart i ∘ point) (rep i z) :=
    chart_point hn (by rw [he]; exact (chart i).map_target (mem_univ z))
  have hq := (affine_pull i hf).contDiffAt (x := z)
  have hl := smooth_lift hn (hf _)
  have hval : lap f ((chart i).symm z) = lapAt f (rep i z) := by
    rw [← he]
    exact lapAt_eq f hn (hl.of_le (by exact WithTop.coe_le_coe.mpr le_top))
  rw [div_symbol ha hn (cof_analytic ha) (drift_cancel ha hn) hq,
    ← weighted_lap L (mem_univ z) hchart hq (cof_image L (mem_univ z) hchart),
    volumeW_rep,hval]

end Levi.CP2.ConeMetric
