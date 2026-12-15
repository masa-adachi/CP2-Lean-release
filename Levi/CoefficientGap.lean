import Levi.PathCriterion

/-!
# Necessary coefficient separation for counterexamples

The radius is uniform over all linear changes of coordinates, because
the bound is applied in the transformed coordinates before pulling back.
-/
noncomputable section
namespace Levi.CP2
open Levi.FlowBox Set Filter Topology

variable {d : ℕ} {F : Form d}

theorem Form.linearPullback_inverse (F : Form d) (T : Vec ≃L[ℂ] Vec) :
    (F.linearPullback T).linearPullback T.symm = F := by
  have he : ((F.linearPullback T).linearPullback T.symm).A = F.A := by
    funext v j
    change (∑ i, (F.linearPullback T).A (T.symm v) i * T.symm (Pi.single j 1) i) = F.A v j
    rw [F.linearPullback_apply,T.apply_symm_apply,T.apply_symm_apply]
    simp [Pi.single_apply]
  have hExt : ∀ G H : Form d, G.A = H.A → G = H := by
    rintro ⟨A,_,_,_⟩ ⟨B,_,_,_⟩ (heq : A = B)
    subst B
    rfl
  exact hExt _ _ he

namespace Jouanolou

theorem excludes_iff_pullback (F : Form d) (T : Vec ≃L[ℂ] Vec) :
    Excludes F ↔ Excludes (F.linearPullback T) :=
  ⟨fun h => h.pullback T, fun h => by simpa only [F.linearPullback_inverse] using h.pullback T.symm⟩

theorem uniform_gap (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Form d, ¬ Excludes F →
      ∀ T : Vec ≃L[ℂ] Vec, ∃ i, δ < coefficientSize (F.linearPullback T) i := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  refine ⟨δ,hδ,fun F hn T => ?_⟩
  by_contra! hb
  exact hn ((excludes_iff_pullback F T).mpr (h _ hb))

theorem counterexample_gap (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Form d,
      (¬ F.HitsSingularities ∨
       (∃ K, SmoothLeviFlat K ∧ F.Tangent K ∧ ∀ v ∈ cone K, F.A v ≠ 0)) →
      ∀ T : Vec ≃L[ℂ] Vec, ∃ i, δ < coefficientSize (F.linearPullback T) i := by
  obtain ⟨δ,hδ,h⟩ := uniform_gap hd
  refine ⟨δ,hδ,fun F hf => h F ?_⟩
  intro he
  rcases hf with hn|⟨K,hk,ht,hreg⟩
  · exact hn he.path_closure
  · obtain ⟨v,hv,hz⟩ := he.smooth_hit hk ht
    exact hreg v hv hz

theorem excludes_of_limit (hd : 2 ≤ d) (T : ℕ → (Vec ≃L[ℂ] Vec))
    (hl : ∀ i, Tendsto (fun n => coefficientSize (F.linearPullback (T n)) i) atTop (𝓝 0)) :
    Excludes F := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  have hall : ∀ᶠ n in atTop, ∀ i, coefficientSize (F.linearPullback (T n)) i ≤ δ :=
    eventually_all.mpr fun i => (hl i).eventually (ge_mem_nhds hδ)
  obtain ⟨n,hn⟩ := hall.exists
  exact (excludes_iff_pullback F (T n)).mpr (h _ hn)

end Jouanolou
end Levi.CP2
