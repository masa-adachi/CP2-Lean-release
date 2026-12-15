import Levi.BoxComparison
import Levi.GluedEnergy

/-!
# The weighted logarithmic correction on a common sub-box

We use finitely many changes of transverse coordinates at a point of the base
chart. The weights may vary in both coordinates. All energy estimates are
derived from the disk lifting property and the saturated witness.
-/

noncomputable section
namespace Levi.CP2.Transition
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Transverse
open scoped ContDiff

variable {I ι : Type*} [Fintype ι] {B : Boxes P I} {K : Set P}
  {x : P} {i : I} {j : ι → I} (A : ∀ l, Transition B K i (j l) x)

/-- The local correction to the base logarithmic density. -/
def correction (w : ι → ℂ × ℂ → ℝ) : ℂ × ℂ → ℝ :=
  overlapSum w (fun l => (A l).logRatio)

variable {w : ι → ℂ × ℂ → ℝ}

theorem correction_zero (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : ∀ l, x ∈ (B.e (j l)).source)
    (hw : ∀ l, ContinuousAt (w l) (B.e i x)) :
    Tendsto (fun y => correction A w (B.e i y)) (𝓝[Kᶜ] x) (𝓝 0) := by
  have ht (l : ι) : Tendsto (fun y => w l (B.e i y) * (A l).logRatio (B.t i y))
      (𝓝[Kᶜ] x) (𝓝 (w l (B.e i x) * 0)) :=
    Tendsto.mul ((hw l).comp ((B.e i).continuousAt hi)).continuousWithinAt
      ((A l).log_zero hk hx hi (hj l))
  simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
    (fun l _ => ht l)

/-- Integrated squared norm for the product derivative, together with the
weighted zeroth-order term. This holds up to the transverse trace. -/
theorem correction_energy (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    {D V : Set ℂ} (hD : IsCompact D) (hV : IsCompact V)
    (hs : ∀ l, V ⊆ (A l).common)
    (hw : ∀ l, ∀ p ∈ D ×ˢ V, ContDiffAt ℝ 1 (w l) p) :
    IntegrableOn (fun p => ‖fderiv ℝ (correction A w) p‖ ^ 2 +
      (diskDensity (offTrace B K i) p.2 * correction A w p) ^ 2)
        (D ×ˢ (V ∩ offTrace B K i)) volume := by
  apply glued_energy (h := fun l => (A l).logRatio) hD hV (transverse_open_of_witness hk i) hw
  · exact fun l t ht => ((A l).equation hl ⟨hs l ht.1,ht.2⟩).1.of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  · exact fun t ht => (hl _ _ ht.2).smooth_density.continuousAt.continuousWithinAt
  · intro l t ht
    have h := hs l ht.1
    exact (A l).log_limit hk h.1.1 h.2 ht.2 h.1.2
  · exact fun l => (A l).energy hk hl hV (hs l)

/-- Existence of a product of compact neighborhoods inside the base chart
where all transverse comparisons are available and the energy is finite. -/
theorem local_correction_energy (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (hi : x ∈ (B.e i).source) (hj : ∀ l, x ∈ (B.e (j l)).source)
    (hw : ∀ l, ContDiffAt ℝ 1 (w l) (B.e i x)) :
    ∃ D ∈ 𝓝 (B.e i x).1, ∃ V ∈ 𝓝 (B.t i x),
      IsCompact D ∧ IsCompact V ∧ D ×ˢ V ⊆ (B.e i).target ∧
      (∀ l, V ⊆ (A l).common) ∧
      IntegrableOn (fun p => ‖fderiv ℝ (correction A w) p‖ ^ 2 +
        (diskDensity (offTrace B K i) p.2 * correction A w p) ^ 2)
        (D ×ˢ (V ∩ offTrace B K i)) volume := by
  have hc : {t | ∀ l, t ∈ (A l).common} ∈ 𝓝 (B.t i x) :=
    eventually_all.mpr fun l => (A l).common_open.mem_nhds ((A l).center_mem hi (hj l))
  have hr : {p | ∀ l, ContDiffAt ℝ 1 (w l) p} ∈ 𝓝 (B.e i x) :=
    eventually_all.mpr fun l => (hw l).eventually (by simp)
  obtain ⟨d,hd,v,hv,hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem ((B.e i).open_target.mem_nhds ((B.e i).map_source hi)) hr)
  obtain ⟨D,⟨hd',hD⟩,hdD⟩ := (compact_basis_nhds _).mem_iff.mp hd
  obtain ⟨V,⟨hv',hV⟩,hvV⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem hv hc)
  have hp : D ×ˢ V ⊆ d ×ˢ v := fun _ h => ⟨hdD h.1,(hvV h.2).1⟩
  have hs : ∀ l, V ⊆ (A l).common := fun l _ h => (hvV h).2 l
  exact ⟨D,hd',V,hv',hD,hV,fun _ h => (hsub (hp h)).1,hs,
    correction_energy A hk hl hD hV hs (fun l _ h => (hsub (hp h)).2 l)⟩


/-- The plaque derivative has limit zero even without dividing by the
transverse density. The ratios are constant along each plaque. -/
theorem correction_leaf_zero (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : ∀ l, x ∈ (B.e (j l)).source)
    (hw : ∀ l, ContDiffAt ℝ 1 (w l) (B.e i x)) :
    Tendsto (fun y => fderiv ℝ (fun z => correction A w (z,B.t i y)) (B.e i y).1)
      (𝓝[Kᶜ] x) (𝓝 0) := by
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  have he : Tendsto (B.e i) (𝓝[Kᶜ] x) (𝓝 (B.e i x)) :=
    ((B.e i).continuousAt hi).continuousWithinAt
  have ht (l : ι) : Tendsto (fun y => (A l).logRatio (B.t i y) •
      (fderiv ℝ (w l) (B.e i y)).comp L) (𝓝[Kᶜ] x) (𝓝 0) := by
    have h₁ : ContinuousAt (fun p => (fderiv ℝ (w l) p).comp L) (B.e i x) :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip L).continuous.continuousAt.comp
        ((hw l).fderiv_right (m:=0) (by simp)).continuousAt
    simpa only [zero_smul] using ((A l).log_zero hk hx hi (hj l)).smul (h₁.tendsto.comp he)
  have hsum := tendsto_finset_sum Finset.univ (fun l _ => ht l)
  rw [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  have hr : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, ContDiffAt ℝ 1 (w l) (B.e i y) :=
    eventually_all.mpr fun l => he.eventually ((hw l).eventually (by simp))
  filter_upwards [hr] with y hy
  have hp : HasFDerivAt (fun z => (z,B.t i y)) L (B.e i y).1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hD (l : ι) : HasFDerivAt (fun z => w l (z,B.t i y) * (A l).logRatio (B.t i y))
      ((A l).logRatio (B.t i y) • (fderiv ℝ (w l) (B.e i y)).comp L) (B.e i y).1 := by
    have h₁ := ((hy l).differentiableAt le_rfl).hasFDerivAt.comp
      (f := fun z => (z,B.t i y)) (B.e i y).1 hp
    simpa only [smul_zero,zero_add] using
      h₁.mul (hasFDerivAt_const ((A l).logRatio (B.t i y)) _)
  exact (HasFDerivAt.sum (u:=Finset.univ) (fun l _ => hD l)).fderiv.symm

private theorem term_bound (D : ℂ × ℂ →L[ℝ] ℝ) (H : ℂ →L[ℝ] ℝ) (w h r : ℝ)
    (hr : 0 < r) :
    ‖w • H.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) + h • D‖ / r ≤
      ‖w‖ * (‖H‖ / r) + ‖h‖ * (‖D‖ / r) := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hr.le
  apply (norm_add_le _ _).trans
  have h₁ := (H.opNorm_comp_le (ContinuousLinearMap.snd ℝ ℂ ℂ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
  exact add_le_add ((norm_smul_le w _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    (norm_smul_le h D)


/-- The full product differential is small compared to the transverse density
on approach to the deleted set. -/
theorem correction_gradient_zero (hk : B.atlas.Witness K) (hl : DiskLifting B K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) (hj : ∀ l, x ∈ (B.e (j l)).source)
    (hw : ∀ l, ContDiffAt ℝ 1 (w l) (B.e i x)) :
    Tendsto (fun y => ‖fderiv ℝ (correction A w) (B.e i y)‖ /
      diskDensity (offTrace B K i) (B.t i y)) (𝓝[Kᶜ] x) (𝓝 0) := by
  let r := fun y => diskDensity (offTrace B K i) (B.t i y)
  have hr : Tendsto r (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
  have he : Tendsto (B.e i) (𝓝[Kᶜ] x) (𝓝 (B.e i x)) :=
    ((B.e i).continuousAt hi).continuousWithinAt
  have ht (l : ι) : Tendsto (fun y => ‖w l (B.e i y)‖ *
      (‖fderiv ℝ (A l).logRatio (B.t i y)‖ / r y) +
      ‖(A l).logRatio (B.t i y)‖ * (‖fderiv ℝ (w l) (B.e i y)‖ / r y))
      (𝓝[Kᶜ] x) (𝓝 0) := by
    have hg := (A l).gradient_zero hk hl hx hi (hj l)
    have hv := (((hw l).fderiv_right (m:=0) (by simp)).continuousAt.tendsto.comp he).norm
    simpa only [mul_zero,add_zero] using
      ((((hw l).continuousAt.tendsto.comp he).norm.mul hg).add
        (((A l).log_zero hk hx hi (hj l)).norm.mul (hv.div_atTop hr)))
  have hsum := tendsto_finset_sum Finset.univ (fun l _ => ht l)
  rw [Finset.sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with y hy
    exact div_nonneg (norm_nonneg _) hy.le
  have hreg : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, ContDiffAt ℝ 1 (w l) (B.e i y) :=
    eventually_all.mpr fun l => he.eventually ((hw l).eventually (by simp))
  have hs : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, B.t i y ∈ (A l).common ∩ offTrace B K i :=
    eventually_all.mpr fun l => (offTrace_tendsto hk.saturated hi).eventually
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((A l).common_open.mem_nhds
        ((A l).center_mem hi (hj l)))) self_mem_nhdsWithin)
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hreg,hs] with y hy hyw hys
  let J (l : ι) := w l (B.e i y) •
    (fderiv ℝ (A l).logRatio (B.t i y)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) +
    (A l).logRatio (B.t i y) • fderiv ℝ (w l) (B.e i y)
  have hD (l : ι) : HasFDerivAt (fun z : ℂ × ℂ => w l z * (A l).logRatio z.2) (J l) (B.e i y) := by
    have hv := ((A l).equation hl (hys l)).1.differentiableAt (by simp)
    exact ((hyw l).differentiableAt le_rfl).hasFDerivAt.mul
      (hv.hasFDerivAt.comp (f:=Prod.snd) (B.e i y) hasFDerivAt_snd)
  have ho : fderiv ℝ (correction A w) (B.e i y) = ∑ l, J l :=
    (HasFDerivAt.sum (u:=Finset.univ) (fun l _ => hD l)).fderiv
  rw [ho]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) hy.le).trans
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun l _ => term_bound _ _ _ _ _ hy

end Levi.CP2.Transition
