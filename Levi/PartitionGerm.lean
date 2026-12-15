import Levi.BoxPartition

/-!
# A local finite expansion of the reference metric

Near a chosen point of the compact set only weights whose closed supports
contain the point contribute. Reindex them by a finite ordinal so estimates
on a finite family of overlaps apply on one neighborhood.
-/

namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P}

theorem BoxPartition.germ {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (A : BoxPartition B K j χ) (f : I → P → ℝ) (r : P → ℝ) {x : P} (hx : x ∈ K) :
    ∃ (m : ℕ) (k : Fin m → I) (w : Fin m → P → ℝ),
      (∀ l, x ∈ (B.e (k l)).source) ∧
      (∀ l, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (w l)) ∧
      ∀ᶠ y in 𝓝 x, (∀ l, 0 ≤ w l y) ∧ ∑ l, w l y = 1 ∧
        BoxPartition.average χ (fun l => f (j l)) y =
          r y + ∑ l, w l y * (f (k l) y - r y) := by
  classical
  obtain ⟨s,hs,hbox,hw⟩ := A.localize hx
  obtain ⟨t,ht,_,hf⟩ := A.local_average_sub (fun l => f (j l)) r hx
  have hts : t = s := Finset.ext fun l => (ht l).trans (hs l).symm
  subst t
  let e (l : Fin s.card) := (s.equivFin.symm l).val
  have reindex (g : Fin n → ℝ) : (∑ l, g (e l)) = ∑ l ∈ s, g l :=
    (s.equivFin.symm.sum_comp (fun i => g i.val)).trans (Finset.sum_attach s g)
  refine ⟨s.card, fun l => j (e l), fun l => χ (e l),
    fun l => hbox _ (s.equivFin.symm l).property, fun l => A.smooth (e l), ?_⟩
  filter_upwards [hw,hf] with y hy he
  refine ⟨fun l => (A.range (e l) y).1, (reindex (fun l => χ l y)).trans hy.1, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact he.trans (reindex (fun l => χ l y * (f (j l) y - r y))).symm

end Levi.CP2
