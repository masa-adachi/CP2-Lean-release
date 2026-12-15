import Levi.BoxSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Comparison of the projector distance with smooth coordinates

An affine coordinate pair extends to the open set of matrices where a
diagonal entry does not vanish. In the other direction the affine
representative has a positive squared norm. Both directions are locally
Lipschitz for the subspace metric used on the projective plane.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox
open scoped ComplexConjugate NNReal Manifold ContDiff

/-- The projector expression in a standard affine chart. -/
theorem chart_projector_smooth (i : Fin 3) (z : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (fun w => proj (rep i w)) z := by
  have hs (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => rep i w j) z :=
    (rep_coord_analytic i j z).contDiffAt.restrict_scalars ℝ
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun w => conj (rep i w j)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (hs j)
  have hw : ContDiffAt ℝ ∞ (fun w => (weight (rep i w) : ℂ)) z := by
    simp only [weight,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj]
    exact ContDiffAt.sum (f := fun k w => rep i w k * conj (rep i w k))
      (fun k _ => (hs k).mul (hc k))
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro k
  simp only [proj,div_eq_mul_inv]
  exact ((hs j).mul (hc k)).mul (hw.inv (weight_ne (rep_ne i z)))

theorem chart_symm_lip (i : Fin 3) :
    LocallyLipschitz ((chart i).symm : (ℂ × ℂ) → P) := by
  intro z
  obtain ⟨K,U,hu,hl⟩ := ((chart_projector_smooth i z).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  exact ⟨K,U,hu,fun _ hx _ hy => hl hx hy⟩

private def extendChart (j : Fin 3) (m : Mat) :=
  (m (j+1) j / m j j, m (j+2) j / m j j)

private theorem extendChart_smooth {j : Fin 3} {p : P} (hp : p ∈ (chart j).source) :
    ContDiffAt ℂ ∞ (extendChart j) p.val := by
  have hc (k : Fin 3) : ContDiffAt ℂ ∞ (fun m : Mat => m k j) p.val :=
    ((contDiff_apply ℂ ℂ j).comp (contDiff_apply ℂ Vec k)).contDiffAt
  exact ((hc (j+1)).div (hc j) hp).prodMk ((hc (j+2)).div (hc j) hp)

/-- A local real smoothness hypothesis in one chart suffices for the
metric estimate on the projector subspace. -/
theorem lipschitz_near_of_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : P} {j : Fin 3} {f : P → V} (hp : p ∈ (chart j).source)
    (hf : ContDiffAt ℝ 1 (f ∘ (chart j).symm) (chart j p)) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 p, LipschitzOnWith L f U := by
  have ha : ContDiffAt ℝ 1 (extendChart j) p.val :=
    ((extendChart_smooth hp).restrict_scalars ℝ).of_le (by simp)
  have hd := hf.comp p.val ha
  obtain ⟨L,U,hu,hl⟩ := hd.exists_lipschitzOnWith
  have hm : (Subtype.val : P → Mat) ⁻¹' U ∈ 𝓝 p :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hu
  refine ⟨L,_,inter_mem hm ((chart j).open_source.mem_nhds hp),?_⟩
  intro x hx y hy
  have he : edist (f ((chart j).symm (chart j x))) (f ((chart j).symm (chart j y))) ≤
      L * edist x y := hl hx.1 hy.1
  rwa [(chart j).left_inv hx.2,(chart j).left_inv hy.2] at he

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d}

theorem Presents.transverse_lip (h : Presents F B) {x : P} {i : I} (hi : x ∈ (B.e i).source) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L (B.t i) U := by
  obtain ⟨j,hj⟩ := chart_cover x
  apply lipschitz_near_of_chart hj
  exact ((h.forward_box_analytic hi hj).contDiffAt.restrict_scalars ℝ).snd

end Levi.CP2
