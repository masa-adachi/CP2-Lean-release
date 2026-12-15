import Levi.ProjectiveFoliation

/-!
# Tangent vectors to the cone over a saturated set

A transverse coordinate with zero first derivative can be frozen with an
error of order o(z). For the inverse chart this follows from strict
differentiability of its analytic lift. Only continuity of the longitudinal
coordinate of the forward chart is used. In particular there is no
assumption that the saturated set itself is differentiable.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Asymptotics
open Levi.FlowBox

/-- Freezing the second coordinate costs zero to first order, even if
the first coordinate of β is only continuous at zero. -/
private theorem frozen_error {β : ℂ → ℂ × ℂ} {U : ℂ × ℂ → Vec} {c : ℂ → ℂ}
    (hb : ContinuousAt β 0) (hd : HasDerivAt (fun z => (β z).2) 0 0)
    (hu : AnalyticAt ℂ U (β 0)) (hc : ContinuousAt c 0) :
    HasDerivAt (fun z => c z • (U ((β z).1, (β 0).2) - U (β z))) 0 0 := by
  let α : ℂ → ℂ × ℂ := fun z => ((β z).1, (β 0).2)
  have hα : Tendsto α (𝓝 0) (𝓝 (β 0)) :=
    hb.fst.tendsto.prodMk_nhds tendsto_const_nhds
  have hd' : (fun z => (β z).2 - (β 0).2) =o[𝓝 (0 : ℂ)] (fun z => z) := by
    simpa only [smul_zero, sub_zero] using hasDerivAt_iff_isLittleO.mp hd
  have he : (fun z => α z - β z) =o[𝓝 (0 : ℂ)] (fun z => z) := by
    have h0 : (fun _ => (0 : ℂ)) =o[𝓝 (0 : ℂ)] (fun z => z) :=
      isLittleO_zero _ _
    apply (h0.prod_left hd'.neg_left).congr' _ (EventuallyEq.refl _ _)
    apply Eventually.of_forall
    intro z
    ext <;> simp [α]
  have hbig : (fun z => U (α z) - U (β z)) =O[𝓝 (0 : ℂ)] (fun z => α z - β z) :=
    hu.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hα.prodMk_nhds hb.tendsto)
  have h := (hc.tendsto.isBigO_one ℂ).smul_isLittleO (hbig.trans_isLittleO he)
  rw [hasDerivAt_iff_isLittleO]
  simpa only [α, sub_self, sub_zero, smul_zero, one_smul] using h

/-- Two continuous lifts of the same projective curve differ by a
continuous scalar in a neighborhood of the origin. -/
private theorem compare_lifts {γ V : ℂ → Vec} (hc : ContinuousAt γ 0)
    (hV : ContinuousAt V 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hv : V z ≠ 0, ∃ hg : γ z ≠ 0,
      CP2.mk (V z) hv = CP2.mk (γ z) hg) :
    ∃ c : ℂ → ℂ, ContinuousAt c 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), γ z = c z • V z := by
  obtain ⟨hv,_⟩ := h.self_of_nhds
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have hVi : ContinuousAt (fun z => V z i) 0 :=
    (continuous_apply i).continuousAt.comp hV
  have hγi : ContinuousAt (fun z => γ z i) 0 :=
    (continuous_apply i).continuousAt.comp hc
  refine ⟨fun z => γ z i / V z i, hγi.div hVi hi, ?_⟩
  filter_upwards [h, hVi.eventually_ne hi] with z hz hz'
  obtain ⟨h₁,h₂,he⟩ := hz
  obtain ⟨a,_,ha⟩ := (mk_eq_iff h₁ h₂).mp he
  rw [ha, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hz']

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- Every vector annihilated by the defining form is the derivative at
zero of a parametrized curve locally in the cone over K. -/
theorem Presents.cone_curve (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {v : Vec} (hv : v ≠ 0) (hp : CP2.mk v hv ∈ K)
    {w : Vec} (hw : (∑ j, F.A v j * w j) = 0) :
    ∃ δ : ℂ → Vec, δ 0 = v ∧ HasDerivAt δ w 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hn : δ z ≠ 0, CP2.mk (δ z) hn ∈ K := by
  let γ : ℂ → Vec := fun z => v + z • w
  have h0 : γ 0 = v := by simp [γ]
  have hd : HasDerivAt γ w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v
  have hn : γ 0 ≠ 0 := h0 ▸ hv
  have hp0 : point (γ 0) ∈ K := by rwa [h0, point_eq hv]
  obtain ⟨i, hi⟩ := hK.regular hp0
  let β : ℂ → ℂ × ℂ := fun z => B.e i (point (γ z))
  have hproj := (continuousAt_point hn).comp hd.continuousAt
  have hβ : ContinuousAt β 0 := ((B.e i).continuousAt hi).comp (f := point ∘ γ) hproj
  obtain ⟨a,_,ha⟩ := h.differential i v hv (by rwa [← h0])
  have hτ : HasDerivAt (fun z => (β z).2) 0 0 := by
    simpa only [hw, mul_zero] using ha γ 0 w h0 hd
  obtain ⟨U, hu, he⟩ := h.hol i _ hi
  have hup : ContinuousAt (fun z => U (β z)) 0 := hu.continuousAt.comp (f := β) hβ
  have hP : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ h₁ : U (β z) ≠ 0, ∃ h₂ : γ z ≠ 0,
      CP2.mk (U (β z)) h₁ = CP2.mk (γ z) h₂ := by
    filter_upwards [hβ.tendsto.eventually he, hd.continuousAt.eventually_ne hn,
      hproj.tendsto.eventually ((B.e i).open_source.eventually_mem hi)] with z hzu hzg hzi
    obtain ⟨hu',he'⟩ := hzu
    exact ⟨hu',hzg,he'.trans (((B.e i).left_inv hzi).trans (point_eq hzg))⟩
  obtain ⟨c,hc,heq⟩ := compare_lifts hd.continuousAt hup hP
  let α : ℂ → ℂ × ℂ := fun z => ((β z).1, (β 0).2)
  have hα : Tendsto α (𝓝 0) (𝓝 (β 0)) :=
    hβ.fst.tendsto.prodMk_nhds tendsto_const_nhds
  let δ : ℂ → Vec := fun z => c z • U (α z)
  have heδ : δ 0 = v := heq.self_of_nhds.symm.trans h0
  have hdδ : HasDerivAt δ w 0 := by
    have hh := hd.add (frozen_error hβ hτ hu hc)
    rw [add_zero] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [heq] with z hz
    change c z • U (α z) = γ z + c z • (U (α z) - U (β z))
    rw [hz, smul_sub]
    abel
  refine ⟨δ,heδ,hdδ,?_⟩
  filter_upwards [hα.eventually he, hdδ.continuousAt.eventually_ne (heδ ▸ hv),
    hα.eventually ((B.e i).open_target.eventually_mem ((B.e i).map_source hi))] with z hzu hzd hzt
  obtain ⟨hu',he'⟩ := hzu
  have hcz : c z ≠ 0 := by
    intro hz
    exact hzd (by simp [δ,hz])
  have hk := (mk_eq_iff hu' hzd).mpr ⟨c z,hcz,rfl⟩
  refine ⟨hzd,?_⟩
  rw [← hk, he']
  apply hK.saturated hp0
  refine B.atlas.step_leaf ⟨i,hi,(B.e i).map_target hzt,?_⟩
  change (β 0).2 = (B.e i ((B.e i).symm (α z))).2
  rw [(B.e i).right_inv hzt]

/-- Differentiation of a local equation along the curves in the cone. -/
theorem Presents.cone_kernel (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hz : ∀ u (hu : u ≠ 0), CP2.mk u hu ∈ K → g u = 0)
    {v : Vec} (hv : v ≠ 0) (hp : CP2.mk v hv ∈ K) (hg : DifferentiableAt ℂ g v)
    {w : Vec} (hw : (∑ j, F.A v j * w j) = 0) :
    fderiv ℂ g v w = 0 := by
  obtain ⟨δ,h0,hd,hm⟩ := h.cone_curve hK hv hp hw
  rw [← h0] at hg ⊢
  apply (hg.hasFDerivAt.comp_hasDerivAt _ hd).unique
  apply (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
  filter_upwards [hm] with z hz'
  obtain ⟨hn,hp'⟩ := hz'
  exact hz _ hn hp'

/-- A differentiable equation cutting out a set containing the cone has
differential proportional to the defining conormal on the cone. The
proportionality factor can be zero at a critical point. -/
theorem Presents.cone_dependenceAt (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hz : ∀ u (hu : u ≠ 0), CP2.mk u hu ∈ K → g u = 0)
    {v : Vec} (hv : v ≠ 0) (hp : CP2.mk v hv ∈ K) (hg : DifferentiableAt ℂ g v) :
    ∃ c : ℂ, ∀ w : Vec, fderiv ℂ g v w = c * ∑ j, F.A v j * w j := by
  obtain ⟨i,hi⟩ := nonzero_coord ((h.regular v hv).mp (hK.regular hp))
  let u : Vec := fun j => if j = i then (F.A v i)⁻¹ else 0
  have hu : (∑ j, F.A v j * u j) = 1 := by
    simp [u, mul_ite, hi]
  refine ⟨fderiv ℂ g v u, fun w => ?_⟩
  let b := ∑ j, F.A v j * w j
  have hw : (∑ j, F.A v j * (w - b • u) j) = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (F.A v _) b]
    rw [← Finset.mul_sum, hu, mul_one]
    exact sub_self b
  have hk := h.cone_kernel hK hz hv hp hg hw
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm b] at hk
  exact hk

theorem Presents.cone_dependence (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (hg : Differentiable ℂ g)
    (hz : ∀ u (hu : u ≠ 0), CP2.mk u hu ∈ K → g u = 0)
    {v : Vec} (hv : v ≠ 0) (hp : CP2.mk v hv ∈ K) :
    ∃ c : ℂ, ∀ w : Vec, fderiv ℂ g v w = c * ∑ j, F.A v j * w j :=
  h.cone_dependenceAt hK hz hv hp (hg v)

end Levi.CP2
