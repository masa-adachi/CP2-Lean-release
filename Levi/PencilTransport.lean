import Levi.PencilInterior
import Levi.PencilClusters

/-!
# Transport of the limiting fiber jet

The bounded coordinate used to study a surviving component need not be
the coordinate in which the trace is computed. The value and both real
fiber derivatives have a limit after a continuously differentiable
change of variables and addition of a smooth logarithmic correction.
The change of variables identity is assumed only on regular parameters.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex
open scoped ContDiff

/-- Data in a bounded local frame near an interior point of a limiting cut. -/
structure InteriorChart (G : MetricFamily) (K : Set ℂ) (z c : ℂ) where
  S : Surviving (𝓝[Kᶜ] z)
  control : S.ChartControl
  smoothP : ∀ w ∈ S.D, ContDiffAt ℝ ∞ S.P w
  lower : ∀ x ∈ S.D, ∃ m : ℝ, ∀ᶠ p in (𝓝[Kᶜ] z) ×ˢ 𝓝 x, m ≤ S.U p.1 p.2
  W : ℂ × ℂ → ℂ
  b : ℂ × ℂ → ℝ
  smoothW : ContDiffAt ℝ 1 W (z,c)
  smoothb : ContDiffAt ℝ 1 b (z,c)
  inside : W (z,c) ∈ S.D
  change : ∀ᶠ p in (𝓝[Kᶜ] z) ×ˢ 𝓝 c, G.U p = S.U p.1 (W p) + b p

namespace InteriorChart
variable {G : MetricFamily} {K : Set ℂ} {z c : ℂ} (h : InteriorChart G K z c)

private theorem near : ((𝓝[Kᶜ] z) ×ˢ 𝓝 c) ≤ 𝓝 (z,c) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

private theorem change_germ :
    ∀ᶠ p in (𝓝[Kᶜ] z) ×ˢ 𝓝 c, (fun y => G.U (p.1,y)) =ᶠ[𝓝 p.2]
      (fun y => h.S.U p.1 (h.W (p.1,y)) + h.b (p.1,y)) := by
  obtain ⟨s,hs,t,ht,he⟩ := eventually_prod_iff.mp h.change
  filter_upwards [hs.prod_mk (eventually_eventually_nhds.mpr ht)] with p hp
  exact hp.2.mono fun y hy => he hp.1 hy

private theorem coordinates :
    Tendsto (fun p : ℂ × ℂ => (p.1,h.W p))
      ((𝓝[Kᶜ] z) ×ˢ 𝓝 c) ((𝓝[Kᶜ] z) ×ˢ 𝓝 (h.W (z,c))) :=
  tendsto_fst.prodMk (h.smoothW.continuousAt.tendsto.mono_left near)

private theorem interior_regular : ∀ᶠ p in (𝓝[Kᶜ] z) ×ˢ 𝓝 c,
    DifferentiableAt ℝ (h.S.U p.1) (h.W p) := by
  obtain ⟨C,⟨hc,hk⟩,hs⟩ :=
    (compact_basis_nhds _).mem_iff.mp (h.S.openD.mem_nhds h.inside)
  have hg : ∀ᶠ v in 𝓝 (h.W (z,c)), v ∈ C := hc
  filter_upwards [h.coordinates.eventually ((h.control.regular C hk hs).prod_mk hg)] with p hp
  exact (hp.1 _ hp.2).1.differentiableAt (by simp)

private theorem chain_rule (v : ℂ) :
    ∀ᶠ p in (𝓝[Kᶜ] z) ×ˢ 𝓝 c, fderiv ℝ (fun y => G.U (p.1,y)) p.2 v =
      fderiv ℝ (h.S.U p.1) (h.W p) (fderiv ℝ h.W p (0,v)) + fderiv ℝ h.b p (0,v) := by
  filter_upwards [h.change_germ, h.interior_regular,
    (h.smoothW.eventually (by simp)).filter_mono near,
    (h.smoothb.eventually (by simp)).filter_mono near] with p he hu hw hb
  have hin := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hW := (hw.differentiableAt le_rfl).hasFDerivAt.comp p.2 hin
  have hB := (hb.differentiableAt le_rfl).hasFDerivAt.comp p.2 hin
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun ((hu.hasFDerivAt.comp p.2 hW).add hB).fderiv v

private theorem directional {D : ℂ →L[ℝ] ℝ}
    (hd : Tendsto (fun p : ℂ × ℂ => fderiv ℝ (h.S.U p.1) (h.W p))
      ((𝓝[Kᶜ] z) ×ˢ 𝓝 c) (𝓝 D)) (v : ℂ) :
    Tendsto (fun p : ℂ × ℂ => (fderiv ℝ (fun y => G.U (p.1,y)) p.2 v : ℂ))
      ((𝓝[Kᶜ] z) ×ˢ 𝓝 c)
      (𝓝 ((D (fderiv ℝ h.W (z,c) (0,v)) + fderiv ℝ h.b (z,c) (0,v) : ℝ) : ℂ)) := by
  have hw := (h.smoothW.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hb := (h.smoothb.fderiv_right (m := 0) (by norm_num)).continuousAt
  have ha := ((ContinuousLinearMap.apply ℝ ℂ ((0:ℂ),v)).continuous.tendsto _).comp
    (hw.tendsto.mono_left (near (K := K)))
  have hb' := ((ContinuousLinearMap.apply ℝ ℝ ((0:ℂ),v)).continuous.tendsto _).comp
    (hb.tendsto.mono_left (near (K := K)))
  have he : Continuous (fun p : (ℂ →L[ℝ] ℝ) × ℂ => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have ht := ((he.tendsto _).comp (hd.prodMk_nhds ha)).add hb'
  have hf : Tendsto (fun p : ℂ × ℂ => fderiv ℝ (fun y => G.U (p.1,y)) p.2 v)
      ((𝓝[Kᶜ] z) ×ˢ 𝓝 c)
      (𝓝 (D (fderiv ℝ h.W (z,c) (0,v)) + fderiv ℝ h.b (z,c) (0,v))) := by
    apply ht.congr'
    filter_upwards [h.chain_rule v] with p hp using hp.symm
  exact (continuous_ofReal.tendsto _).comp hf

include h in
/-- The value and complex fiber derivative in the original frame have
a joint limit along regular parameters and arbitrary nearby fiber points. -/
theorem limit [NeBot (𝓝[Kᶜ] z)] :
    ∃ a : ℝ, ∃ B : ℂ, Tendsto (fun p : ℂ × ℂ =>
      (G.U p, fiberGradient (fun y => G.U (p.1,y)) p.2))
      ((𝓝[Kᶜ] z) ×ˢ 𝓝 c) (𝓝 (a,B)) := by
  obtain ⟨u,_,_,hu⟩ := (h.control.interiorBounds h.smoothP h.lower).precompact.converges
  have hj := (hu _ h.inside).comp h.coordinates
  have hb := h.smoothb.continuousAt.tendsto.mono_left (near (K := K))
  have hval : Tendsto G.U ((𝓝[Kᶜ] z) ×ˢ 𝓝 c) (𝓝 (u (h.W (z,c)) + h.b (z,c))) :=
    (((continuous_fst.tendsto _).comp hj).add hb).congr'
      (show G.U =ᶠ[(𝓝[Kᶜ] z) ×ˢ 𝓝 c] fun p => h.S.U p.1 (h.W p) + h.b p from h.change).symm
  have hd := (continuous_snd.tendsto _).comp hj
  have hg := ((h.directional hd 1).sub ((h.directional hd I).const_mul I)).div_const 2
  exact ⟨_,_,hval.prodMk_nhds hg⟩

end InteriorChart
end Levi.ConePencil
