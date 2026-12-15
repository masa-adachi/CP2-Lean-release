import Levi.FSBackground
import Levi.Source

/-!
# Localizing the Fubini–Study mean identity

A smooth partition of unity subordinate to the three standard affine
charts splits a global function into three smooth functions supported in
individual charts. Additivity of the Laplacian applies to this exact sum.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set MeasureTheory Levi.Reference
open scoped ContDiff Manifold

/-- Finite additivity of the Laplacian requires smoothness only at x. -/
theorem lap_finset_sum {ι : Type*} (s : Finset ι) {f : ι → P → ℝ} {x : P}
    (hf : ∀ i ∈ s, SmoothScalarAt (f i) x) :
    lap (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, lap (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ : SmoothScalarAt (fun _ => 0) x := contMDiffAt_const
    have h := lap_add h₀ h₀
    simp only [Finset.sum_empty]
    simpa using h.symm
  | @insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, SmoothScalarAt (f j) x :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lap_add hi' (contMDiffAt_finset_sum hs),ih hs]

/-- Reduce the global mean to functions supported in one chart. -/
theorem fs_mean_of_affine
    (h : ∀ i : Fin 3, ∀ {g : P → ℝ}, (∀ x, SmoothScalarAt g x) →
      tsupport g ⊆ (chart i).source → (∫ x, lap g x ∂fs) = 0)
    {f : P → ℝ} (hf : ∀ x, SmoothScalarAt f x) : (∫ x, lap f x ∂fs) = 0 := by
  let U := fun i : Fin 3 => (chart i).source
  have hcov : (univ : Set P) ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (chart_cover x)
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ)
    isClosed_univ U (fun i => (chart i).open_source) hcov
  let g := fun (i : Fin 3) (x : P) => w i x * f x
  have hs (i : Fin 3) (x : P) : SmoothScalarAt (g i) x :=
    ((w i).contMDiff x).smul (hf x)
  have hsum : f = fun x => ∑ i, g i x := by
    funext x
    have he := (finsum_eq_sum_of_fintype (fun i => w i x)).symm.trans
      (w.sum_eq_one (mem_univ x))
    simp only [g,← Finset.sum_mul,he,one_mul]
  have hl : lap f = fun x => ∑ i, lap (g i) x := by
    funext x
    calc
      lap f x = lap (fun y => ∑ i, g i y) x := congrArg (fun a => lap a x) hsum
      _ = _ := lap_finset_sum Finset.univ (fun i _ => hs i x)
  have hi (i : Fin 3) : Integrable (lap (g i)) fs := by
    have hc : Continuous (lap (g i)) :=
      continuous_iff_continuousAt.mpr fun x => (lap_smooth (hs i x)).continuousAt
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hl,integral_finset_sum Finset.univ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => h i (hs i) ?_
  exact (tsupport_mul_subset_left (f := (w i : P → ℝ)) (g := f)).trans (hw i)

end Levi.CP2.ConeMetric
