import Levi.CofactorHessian

/-!
# The volume-weighted projective Laplacian

Cramer's identity rescales each complex Hessian by the squared norm of
the common determinant. Clearing only the positive cone weight avoids
any need to divide by the determinant in this identity.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set
open scoped ContDiff

theorem weighted_lap {e : PartialHomeomorph P Pair} {H : Pair → Vec}
    {U : Set Pair} {x : Pair} {f : P → ℝ}
    (h : LiftOn e U H) (hx : x ∈ U) (ha : AnalyticAt ℂ (e ∘ point) (H x))
    (hf : ContDiffAt ℝ ∞ (f ∘ e.symm) x)
    (hc : ∀ j, cof H j x = delta H x • fderiv ℂ (e ∘ point) (H x) (unitVec j)) :
    volumeW H x * lapAt f (H x) =
      scaleW H x * ∑ j : Fin 3, HessC (f ∘ e.symm) x (cof H j x) := by
  obtain ⟨_,hv,he⟩ := h.2.2 x hx
  have hi : point (H x) ∈ e.source := he.symm ▸ e.map_target (h.2.1 hx)
  have hp : e (point (H x)) = x := by rw [he,e.right_inv (h.2.1 hx)]
  have hf' : ContDiffAt ℝ ∞ (f ∘ e.symm) (e (point (H x))) := by rwa [hp]
  rw [lap_symbol hv hi ha hf',hp]
  simp_rw [hc,hessC_smul]
  rw [← Finset.mul_sum,volumeW,scaleW]
  have hw := (weight_pos hv).ne'
  field_simp
  ring

end Levi.CP2.ConeMetric
