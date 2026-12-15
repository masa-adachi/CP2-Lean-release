import Levi.ConeChain

/-!
# Independence of the homogeneous representative

Replacing v by c • v rescales the complex axis parameter by c⁻¹.
For both the Laplacian and the squared transverse derivative this
contributes the reciprocal of the factor in the new weight.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff

variable {v : Vec} {c : ℂ} {d : ℕ}

theorem line_smul_germ {Y : Type*} (f : P → Y) (hv : v ≠ 0) (hc : c ≠ 0) (j : Fin 3) :
    line f (c • v) j =ᶠ[𝓝 0] line f v j ∘ (fun z : ℂ => c⁻¹ * z) := by
  have hn : axis (c • v) j 0 ≠ 0 := by rw [axis_zero]; exact smul_ne_zero hc hv
  filter_upwards [(axis_analytic (c • v) j 0).continuousAt.eventually_ne hn] with z hz
  have he : axis (c • v) j z = c • axis v j (c⁻¹ * z) := by
    rw [axis,axis,smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  have hn' : axis v j (c⁻¹ * z) ≠ 0 := fun h => hz (by rw [he,h,smul_zero])
  apply congrArg f
  rw [point_eq hz,point_eq hn']
  exact ((mk_eq_iff hn' hz).mpr ⟨c,hc,he⟩).symm

theorem weight_sum_smul (v : Vec) (hc : c ≠ 0) {A B : Fin 3 → ℝ}
    (h : ∀ j, A j = ‖c⁻¹‖ ^ 2 * B j) :
    weight (c • v) * ∑ j, A j = weight v * ∑ j, B j := by
  simp_rw [h]
  rw [← Finset.mul_sum,weight_smul,norm_inv,inv_pow]
  have hn := norm_ne_zero_iff.mpr hc
  field_simp
  ring

theorem lapAt_smul {f : P → ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (h : ContDiffAt ℝ 2 (f ∘ point) v) : lapAt f (c • v) = lapAt f v := by
  unfold lapAt
  apply weight_sum_smul v hc
  intro j
  let g := fun z : ℂ => c⁻¹ * z
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.mul analyticAt_id
  have hd : HasDerivAt g c⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹
  have h₀ : g 0 = 0 := mul_zero _
  have hu : ContDiffAt ℝ 2 (line f v j) (g 0) :=
    ContDiffAt.comp (f := axis v j) (g := f ∘ point) _ (by simpa [h₀] using h)
      ((axis_analytic v j _).contDiffAt.restrict_scalars ℝ)
  rw [planarLap_congr (line_smul_germ f hv hc j), lap_comp hu hg, hd.deriv, h₀]

theorem transSq_smul {t : P → ℂ} (hv : v ≠ 0) (hc : c ≠ 0)
    (h : AnalyticAt ℂ (t ∘ point) v) : transSq t (c • v) = transSq t v := by
  unfold transSq
  apply weight_sum_smul v hc
  intro j
  let g := fun z : ℂ => c⁻¹ * z
  have hd : HasDerivAt g c⁻¹ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹
  have h₀ : g 0 = 0 := mul_zero _
  have hu : AnalyticAt ℂ (line t v j) (g 0) :=
    AnalyticAt.comp (f := axis v j) (g := t ∘ point) (by simpa [h₀] using h)
      (axis_analytic v j _)
  rw [(line_smul_germ t hv hc j).deriv_eq,
    deriv_comp 0 hu.differentiableAt hd.differentiableAt,hd.deriv,h₀,norm_mul,mul_pow,mul_comm]

theorem massAt_smul (F : Form d) {v : Vec} (hc : c ≠ 0) :
    massAt F (c • v) = massAt F v := by
  have he : F.A (c • v) = c ^ (d+1) • F.A v := funext (F.hom c v)
  have hn := norm_ne_zero_iff.mpr hc
  unfold massAt
  rw [he,weight_smul,weight_smul,mul_pow,norm_pow,← pow_mul,
    mul_comm (d+1) 2,pow_mul,mul_div_mul_left _ _ (by positivity)]

theorem lapAt_eq (f : P → ℝ) (hv : v ≠ 0) (h : ContDiffAt ℝ 2 (f ∘ point) v) :
    lap f (point v) = lapAt f v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [lap,he,lapAt_smul hv hc h]

theorem transSq_eq (t : P → ℂ) (hv : v ≠ 0) (h : AnalyticAt ℂ (t ∘ point) v) :
    trans t (point v) = transSq t v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [trans,he,transSq_smul hv hc h]

theorem massAt_eq (F : Form d) (hv : v ≠ 0) : mass F (point v) = massAt F v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [mass,he,massAt_smul F hc]

end Levi.CP2.ConeMetric
