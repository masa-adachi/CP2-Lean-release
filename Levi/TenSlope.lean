import Levi.TenDefs
import Levi.SlopePatch
import Levi.ClearedSlope

/-!
# A holomorphic affine slope on a ball

Choose coordinates for the base and dual point simultaneously. Center
the base coordinates at a point of the patch and retain a ball of twice
the working radius to allow for complex dilations.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology

def slope (τ : Equiv.Perm (Fin 3)) (L : P → P) (o : D₂) (z : D₂) :=
  -(normalizedDual τ (L ((chart (τ 0)).symm (o+z))) (τ 1))

theorem slope_ball {C U : Set P} {L : P → P} (ho : IsOpen U) (hc : (interior C).Nonempty)
    (hsub : C ⊆ U) (hl : ∀ x ∈ U, LineAt L x) :
    ∃ (τ : Equiv.Perm (Fin 3)) (o : D₂) (r : ℝ), 0 < r ∧ ∀ z ∈ ball (0:D₂) (2*r),
      (chart (τ 0)).symm (o+z) ∈ C ∧ L ((chart (τ 0)).symm (o+z)) ∈ (chart (τ 2)).source ∧
      DifferentiableAt ℂ (slope τ L o) z := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨τ,S,hS,⟨x,hx⟩,hs,hp⟩ := slope_patch (L := L) (isOpen_interior.inter ho)
    ⟨y,hy,hsub (interior_subset hy)⟩ (fun _ h => hl _ h.2)
  let o := chart (τ 0) x
  have ht : ContinuousAt (fun z : D₂ => (chart (τ 0)).symm (o+z)) 0 :=
    ((chart (τ 0)).continuousAt_symm (mem_univ _)).comp (f := fun z : D₂ => o+z)
      (continuousAt_const.add continuousAt_id)
  have h₀ : (chart (τ 0)).symm (o+0) ∈ S := by
    rw [add_zero,(chart (τ 0)).left_inv (hp x hx).1]
    exact hx
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (ht.preimage_mem_nhds (hS.mem_nhds h₀))
  refine ⟨τ,o,d/2,half_pos hd,?_⟩
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  intro z hz
  have hz' : (chart (τ 0)).symm (o+z) ∈ S := hb hz
  obtain ⟨hi,hj⟩ := hp _ hz'
  refine ⟨interior_subset (hs hz').1,hj,?_⟩
  have h := (hl _ (hs hz').2).2.2 _ _ hi hj
  rw [(chart (τ 0)).right_inv (mem_univ _)] at h
  have ha : DifferentiableAt ℂ (fun w : D₂ => o+w) z :=
    differentiableAt_const o |>.add differentiableAt_id
  have hd' := (rep_analytic (τ 2) _).differentiableAt.comp z
    (h.comp (f := fun w : D₂ => o+w) z ha)
  exact (differentiableAt_pi.mp hd' (τ 1)).neg

end Levi.CP2.Ten
