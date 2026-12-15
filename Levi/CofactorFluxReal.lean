import Levi.ConeCofactor

/-!
# Divergence of a real rank-one flux

For a real vector field p and scalar s the flux is
s · dq(p) · p. We compute its divergence by differentiating each
component and then summing using the basis reconstruction formula.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Levi.Transverse.Plaque
open scoped ContDiff

variable {ι : Type} [Fintype ι] {p : Pair → Pair} {a s q : Pair → ℝ} {x : Pair}

private theorem div_times (B : Basis ι ℝ Pair) (ha : DifferentiableAt ℝ a x)
    (hp : DifferentiableAt ℝ p x) :
    (∑ i, fderiv ℝ (fun y => a y * (B.coord i).toContinuousLinearMap (p y)) x (B i)) =
      a x * (∑ i, (B.coord i).toContinuousLinearMap (fderiv ℝ p x (B i))) +
        fderiv ℝ a x (p x) := by
  have he : fderiv ℝ a x (p x) =
      ∑ i, (B.coord i).toContinuousLinearMap (p x) * fderiv ℝ a x (B i) := by
    have h := congrArg (fderiv ℝ a x) (B.sum_repr (p x))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact h.symm
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := (B.coord i).toContinuousLinearMap
  have hL : HasFDerivAt (fun y => (B.coord i).toContinuousLinearMap (p y))
      (L.comp (fderiv ℝ p x)) x := L.hasFDerivAt.comp x hp.hasFDerivAt
  rw [fderiv_mul ha hL.differentiableAt,hL.fderiv]
  rfl

def realFlux (s : Pair → ℝ) (p : Pair → Pair) (q : Pair → ℝ) (L : Cot Pair) (y : Pair) :=
  s y * fderiv ℝ q y (p y) * L (p y)

theorem realFlux_diff (L : Cot Pair) (hs : DifferentiableAt ℝ s x)
    (hp : DifferentiableAt ℝ p x) (hq : ContDiffAt ℝ ∞ q x) :
    DifferentiableAt ℝ (realFlux s p q L) x := by
  have hd := (hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (hs.mul (hd.clm_apply hp)).mul (L.differentiableAt.comp x hp)

theorem div_realFlux (B : Basis ι ℝ Pair) (hs : DifferentiableAt ℝ s x)
    (hp : DifferentiableAt ℝ p x) (hq : ContDiffAt ℝ ∞ q x) :
    (∑ i, fderiv ℝ (realFlux s p q (B.coord i).toContinuousLinearMap) x (B i)) =
      s x * Hess q x (p x) +
      (fderiv ℝ s x (p x) + s x * (∑ i, (B.coord i).toContinuousLinearMap
        (fderiv ℝ p x (B i)))) * fderiv ℝ q x (p x) +
      s x * fderiv ℝ q x (fderiv ℝ p x (p x)) := by
  have hd := (hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold realFlux
  rw [div_times B (hs.mul (hd.clm_apply hp)) hp, fderiv_mul hs (hd.clm_apply hp),
    fderiv_clm_apply hd hp]
  simp only [Hess,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

end Levi.CP2.ConeMetric
