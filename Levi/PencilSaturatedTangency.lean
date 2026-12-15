import Levi.PencilRegularTangency
import Levi.PencilDefining
import Levi.PencilAnalyticSmooth
import Mathlib.Analysis.Complex.OpenMapping

/-!
# From saturated real hypersurfaces to regular tangency

If a holomorphic disc inside a saturated set varies transversely,
its transverse projection contains an open set by the open mapping
theorem. Saturation then puts an entire ambient neighborhood in the
hypersurface, contradicting the regularity of its defining equation.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Set Filter Topology

variable {d : ℕ} {F : Form d} {M : Set P} {ι : Type*} {B : Boxes P ι}

theorem AnalyticHypersurface.no_interior (h : AnalyticHypersurface M)
    (p : P) : M ∉ 𝓝 p := by
  intro hp
  obtain ⟨i,hi,r,_,hn,he⟩ := h.defining p (mem_of_mem_nhds hp)
  have ht : Tendsto (chart i).symm (𝓝 (chart i p)) (𝓝 p) := by
    simpa only [(chart i).left_inv hi] using
      ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto
  have hz : r =ᶠ[𝓝 (chart i p)] fun _ => 0 := by
    filter_upwards [he,ht hp] with z hz hm using hz.mp hm
  exact hn (hz.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) _))

theorem saturated_regular_tangency (h : ∀ p : P, M ∉ 𝓝 p)
    (hB : Presents F B) (hs : B.atlas.Saturated M) : RegularTangency F M := by
  intro v hv _ hr γ hv' ha hm
  obtain ⟨i,hi⟩ := (hB.regular v hv).mpr hr
  change Levi.CP2.mk v hv ∈ (B.e i).source at hi
  rw [← point_eq hv] at hi
  let g (z : ℂ) := B.t i (point (γ z))
  have hn : γ 0 ≠ 0 := hv' ▸ hv
  have hi' : point (γ 0) ∈ (B.e i).source := by rwa [hv']
  have ho : ∀ᶠ z in 𝓝 (0:ℂ), point (γ z) ∈ (B.e i).source :=
    ((continuousAt_point hn).comp ha.continuousAt).eventually ((B.e i).open_source.eventually_mem hi')
  have hg : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn,ho] with z hz hn hi
    obtain ⟨_,_,hd⟩ := hB.differential i _ hn hi
    exact (hd γ z _ rfl hz.differentiableAt.hasDerivAt).differentiableAt
  obtain ⟨a,ha',hd⟩ := hB.differential i _ hv hi
  have hg' : HasDerivAt g (a * pairing F v (deriv γ 0)) 0 :=
    hd γ 0 _ hv' ha.differentiableAt.hasDerivAt
  rcases hg.eventually_constant_or_nhds_le_map_nhds with hc|hc
  · exact (mul_eq_zero.mp (hg'.unique
      ((hasDerivAt_const _ (g 0)).congr_of_eventuallyEq hc))).resolve_left ha'
  have ht : ∀ᶠ t in 𝓝 (g 0), ∀ q ∈ (B.e i).source, B.t i q = t → q ∈ M := by
    apply Eventually.filter_mono hc
    apply eventually_map.mpr
    filter_upwards [hm,ho] with z hz hi q hq he
    exact hs hz (B.atlas.step_leaf ⟨i,hi,hq,he.symm⟩)
  have hl : Tendsto (B.t i) (𝓝 (point (γ 0))) (𝓝 (g 0)) := (B.t_nhds hi').le
  apply False.elim
  apply h (point (γ 0))
  filter_upwards [(B.e i).open_source.mem_nhds hi',hl.eventually ht] with q hq hq'
  exact hq' q hq rfl

theorem AnalyticHypersurface.regularTangency (h : AnalyticHypersurface M)
    (hB : Presents F B) (hs : B.atlas.Saturated M) : RegularTangency F M :=
  saturated_regular_tangency h.no_interior hB hs

theorem AnalyticLeviFlat.no_interior (h : AnalyticLeviFlat M) (p : P) : M ∉ 𝓝 p := by
  intro hm
  obtain ⟨A⟩ := h.patches p (mem_of_mem_nhds hm)
  have ht : Tendsto A.e (𝓝 0) (𝓝 p) := by
    simpa only [A.center] using (A.e.continuousAt A.src).tendsto
  have hr : ∀ᶠ q : ℂ × ℂ in 𝓝 0, q.1.im = 0 := by
    filter_upwards [A.e.open_source.mem_nhds A.src,ht hm] with q hq hq'
    exact (A.flat q hq).mp hq'
  have hi : Tendsto (fun t : ℝ => ((t:ℂ) * Complex.I,(0:ℂ))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto (0:ℝ)).mul_const Complex.I).prodMk_nhds
      (tendsto_const_nhds (x := (0:ℂ)))).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨t,hne,he⟩ := (eventually_mem_nhdsWithin.and (hi.eventually hr)).exists
  exact hne (by simpa using he)

/-- Compact regular saturation of a flattened hypersurface implies
tangency to the presenting homogeneous form. -/
theorem saturated_tangency (h : AnalyticLeviFlat M) (hB : Presents F B)
    (hM : B.atlas.RegularCompact M) : F.Tangent M :=
  (saturated_regular_tangency h.no_interior hB hM.saturated).tangent h.smooth

end Levi.ConePencil
