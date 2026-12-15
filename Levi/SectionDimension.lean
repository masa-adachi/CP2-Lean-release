import Levi.SmoothSection
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lower bounds for the Hausdorff measure of smooth Levi-flat sections

We use the ambient distance of the matrix model, hence do not have to
choose a chart to define the metric on the projective plane. A smooth
coordinate near a point extends to a C¹ function of the matrix entries.
Lipschitz control therefore transfers the interval in the projection
of a section to a positive one-dimensional Hausdorff measure.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal ContDiff

local instance : BorelSpace P :=
  Subtype.borelSpace {p : Mat | ∃ v : Vec, v ≠ 0 ∧ proj v = p}

variable {p : P} {K U : Set P} {q : ℕ} {g : Vec → ℂ}

private def chartFromMatrix (i : Fin 3) (v : Mat) : ℂ × ℂ :=
  (v (i+1) i / v i i, v (i+2) i / v i i)

private theorem chartFromMatrix_smooth {i : Fin 3} (hp : p ∈ (chart i).source) :
    ContDiffAt ℝ 1 (chartFromMatrix i) p.val := by
  have hd (j : Fin 3) : ContDiffAt ℂ 1 (fun v : Mat => v j i) p.val :=
    ((contDiff_apply ℂ ℂ i).comp (contDiff_apply ℂ (Fin 3 → ℂ) j)).contDiffAt
  have hn : p.val i i ≠ 0 := hp
  exact (((hd (i+1)).div (hd i) hn).prodMk ((hd (i+2)).div (hd i) hn)).restrict_scalars ℝ

/-- A real C¹ coordinate function is locally Lipschitz in the metric
inherited from the Hermitian projection matrices. -/
theorem SmoothPatch.lipschitz_coord (S : SmoothPatch K p)
    {f : ℂ × ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0) :
    ∃ C : ℝ≥0, ∃ W ∈ 𝓝 p, LipschitzOnWith C (f ∘ S.e.symm) W := by
  obtain ⟨i,hi⟩ := chart_cover p
  have hs := (S.smooth 0 S.src i (by rwa [S.center])).2
  rw [S.center] at hs
  have hd : ContDiffAt ℝ 1 (S.e.symm ∘ (chart i).symm) (chart i p) := hs.of_le (by simp)
  have he : (S.e.symm ∘ (chart i).symm) (chart i p) = 0 := by
    rw [Function.comp_apply,(chart i).left_inv hi]
    exact (congrArg S.e.symm S.center.symm).trans (S.e.left_inv S.src)
  have hg := (show ContDiffAt ℝ 1 f ((S.e.symm ∘ (chart i).symm) (chart i p))
    by rwa [he]).comp _ hd
  have hh := hg.comp p.val (f := chartFromMatrix i) (chartFromMatrix_smooth hi)
  obtain ⟨C,V,hV,hL⟩ := hh.exists_lipschitzOnWith
  refine ⟨C,(chart i).source ∩ (Subtype.val ⁻¹' V),
    inter_mem ((chart i).open_source.mem_nhds hi)
      (continuousAt_subtype_val.preimage_mem_nhds hV),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  have h := hL.dist_le_mul x.val hx' y.val hy'
  change dist (f (S.e.symm ((chart i).symm (chart i x))))
    (f (S.e.symm ((chart i).symm (chart i y)))) ≤ (C : ℝ) * dist x y at h
  rwa [(chart i).left_inv hx,(chart i).left_inv hy] at h

private theorem positive_of_projection {D A : Set P} {C : ℝ≥0} {f : P → ℝ}
    (h : D ⊆ A) (hl : LipschitzOnWith C f D) (hp : f '' D ∈ 𝓝 (0 : ℝ)) :
    0 < μH[1] A := by
  have hpos : 0 < μH[1] (f '' D) := by
    rw [hausdorffMeasure_real]
    exact measure_pos_of_mem_nhds volume hp
  have hm := hpos.trans_le (hl.hausdorffMeasure_image_le zero_le_one)
  exact (ENNReal.mul_pos_iff.mp hm).2.bot_lt.trans_le (measure_mono h)

/-- The section has positive length in every neighborhood of each
intersection point. No regular-value hypothesis occurs. -/
theorem SmoothLeviFlat.section_measure_at (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hp : p ∈ K ∩ zeros g) (hu : U ∈ 𝓝 p) : 0 < μH[1] ((K ∩ zeros g) ∩ U) := by
  obtain ⟨S⟩ := h.patches p hp.1
  let f := fun x : ℂ × ℝ × ℝ => x.1.re
  let k := fun x : ℂ × ℝ × ℝ => x.2.1
  have hf : ContDiffAt ℝ 1 f 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
  have hk : ContDiffAt ℝ 1 k 0 := contDiffAt_snd.fst
  obtain ⟨C,V,hv,hl⟩ := S.lipschitz_coord hf
  obtain ⟨C',W,hw,hl'⟩ := S.lipschitz_coord hk
  let D := (K ∩ zeros g) ∩ ((U ∩ (V ∩ W)) ∩ S.e.target)
  have hs : D ⊆ (K ∩ zeros g) ∩ U := fun _ hx => ⟨hx.1,hx.2.1.1⟩
  rcases S.section_interval hg hom hp.2 (inter_mem hu (inter_mem hv hw)) with h1|h2
  · exact positive_of_projection hs (hl.mono (fun _ hx => hx.2.1.2.1)) h1
  · exact positive_of_projection hs (hl'.mono (fun _ hx => hx.2.1.2.2)) h2

theorem SmoothLeviFlat.section_dimension_at (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hp : p ∈ K ∩ zeros g) (hu : U ∈ 𝓝 p) : 1 ≤ dimH ((K ∩ zeros g) ∩ U) := by
  simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 1)
    (s := (K ∩ zeros g) ∩ U) (by simpa using (h.section_measure_at hg hom hp hu).ne')

theorem SmoothLeviFlat.section_measure (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    0 < μH[1] (K ∩ zeros g) := by
  obtain ⟨v,hv,hp,hz⟩ := h.discs.meets h.nonempty h.compact g hg hom
  have hx : CP2.mk v hv ∈ K ∩ zeros g := ⟨hp,v,hv,rfl,hz⟩
  simpa using h.section_measure_at hg hom hx (U := univ) univ_mem

theorem SmoothLeviFlat.section_dimension (h : SmoothLeviFlat K)
    (hg : Differentiable ℂ g) (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) :
    1 ≤ dimH (K ∩ zeros g) := by
  simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 1)
    (s := K ∩ zeros g) (by simpa using (h.section_measure hg hom).ne')

theorem no_smooth_of_small_section (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hs : dimH (K ∩ zeros g) < 1) : ¬ SmoothLeviFlat K :=
  fun h => not_lt_of_ge (h.section_dimension hg hom) hs

end Levi.CP2
