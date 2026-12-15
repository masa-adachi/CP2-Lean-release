import Levi.ConeJets

/-!
# The projective Laplacian at a local maximum

Restrict to a real line in each complex coordinate direction. If the
second derivative were positive, the first derivative would be positive
just to the right of the origin, contrary to the mean value theorem.
The projective trace has positive weight, so the resulting inequality
gives the local hypothesis in the shifted Dirichlet comparison theorem.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff

theorem second_nonpos {f d : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) (ha : HasDerivAt d a 0) : a ≤ 0 := by
  by_contra! hp
  have hz : d 0 = 0 := h.hasDerivAt_eq_zero hd.self_of_nhds
  have ht : Tendsto (slope d 0) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.mp ha).mono_left (nhdsGT_le_nhdsNE _)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (d t) t ∧ f t ≤ f 0 ∧
      (0 < t → 0 < d t) := by
    filter_upwards [hd,show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from h,
      eventually_nhdsWithin_iff.mp (ht.eventually (lt_mem_nhds hp))] with t hdt hft hst
    refine ⟨hdt,hft,fun ht' => ?_⟩
    have hpos : 0 < slope d 0 t := hst ht'
    rwa [slope_def_field,hz,sub_zero,sub_zero,div_pos_iff_of_pos_right ht'] at hpos
  obtain ⟨l,r,h₀,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨b,hb,hr⟩ := exists_between h₀.2
  have hall (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt f (d t) t ∧ f t ≤ f 0 ∧ (0 < t → 0 < d t) :=
    hsub ⟨h₀.1.trans_le ht.1,ht.2.trans_lt hr⟩
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f d hb
    (fun y hy => (hall y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (hall y (Ioo_subset_Icc_self hy)).1)
  have hdpos := (hall t (Ioo_subset_Icc_self ht)).2.2 ht.1
  rw [heq] at hdpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hall b (right_mem_Icc.mpr hb.le)).2.1) (sub_nonneg.mpr hb.le))) hdpos

theorem direction_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (h : IsLocalMax f 0) (v : E) :
    fderiv ℝ (fun z => fderiv ℝ f z v) 0 v ≤ 0 := by
  let c : ℝ → E := fun t => t • v
  have h₀ : c 0 = 0 := zero_smul ℝ v
  have hc (t : ℝ) : HasDerivAt c v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hcont : Tendsto c (𝓝 0) (𝓝 0) := h₀ ▸ (hc 0).continuousAt.tendsto
  have hm : IsLocalMax f (c 0) := by rwa [h₀]
  let g := fun z => fderiv ℝ f z v
  have hg : DifferentiableAt ℝ g (c 0) := by
    rw [h₀]
    exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hder : ∀ᶠ t in 𝓝 0, HasDerivAt (f ∘ c) ((g ∘ c) t) t := by
    filter_upwards [hcont.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with t ht
    exact (ht.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hp := second_nonpos (hm.comp_continuous (hc 0).continuousAt) hder
    (hg.hasFDerivAt.comp_hasDerivAt 0 (hc 0))
  rwa [h₀] at hp

theorem planarLap_nonpos {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (h : IsLocalMax f 0) :
    planarLap f 0 ≤ 0 :=
  add_nonpos (direction_nonpos hf h 1) (direction_nonpos hf h Complex.I)

theorem lapAt_max {v : Vec} (hv : v ≠ 0) {f g : P → ℝ} (hf : SmoothScalarAt f (point v))
    (hg : SmoothScalarAt g (point v)) (hm : IsLocalMax (fun x => f x - g x) (point v)) :
    lapAt f v ≤ lapAt g v := by
  apply mul_le_mul_of_nonneg_left _ (weight_pos hv).le
  apply Finset.sum_le_sum
  intro j _
  have ha := line_smooth hv hf j
  have hb := line_smooth hv hg j
  have hc : ContinuousAt (point ∘ axis v j) 0 :=
    (show ContinuousAt point (axis v j 0) by rw [axis_zero]; exact continuousAt_point hv).comp
      (axis_analytic v j 0).continuousAt
  have hi : IsLocalMax (fun x => f x - g x) ((point ∘ axis v j) 0) := by
    rwa [Function.comp_apply,axis_zero]
  rw [← sub_nonpos,← planarLap_sub ha hb]
  exact planarLap_nonpos (ha.sub hb) (hi.comp_continuous hc)

theorem lap_max : AtMax lap := by
  intro f g x hf hg hm
  exact lapAt_max (liftP_ne x) (by rwa [point_liftP]) (by rwa [point_liftP])
    (by rwa [point_liftP])

end Levi.CP2.ConeMetric
