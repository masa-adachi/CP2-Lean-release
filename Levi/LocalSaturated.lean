import Levi.LocalTangent
import Levi.LocalAffine
import Levi.BoxSmooth
import Levi.Retain
import Levi.DirectionAgreement

/-!
# Tangent analytic discs force saturation

The transverse coordinate has zero derivative along a tangent disc.
The other coordinate is analytic and nonconstant, so its image contains
a neighbourhood even when the parametrization is ramified.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {K U : Set P} {L : P → P}

/-- An atlas presenting a homogeneous form has holomorphic coordinates
in both directions. -/
theorem Presents.holomorphicBoxes (h : Presents F B) : HolomorphicBoxes B where
  forward _ _ hi _ hj := h.forward_box_analytic hi hj
  inverse i _ hi j hj := h.hol.affine i hi j hj

private theorem transverse_const {f : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f 0 z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = f 0 := by
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (fun y hy => (hd hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hd hy).deriv) hz (Metric.mem_ball_self hr)

/-- Once the transverse coordinate is constant the disc covers a whole
plaque germ, even if it is ramified at the centre. -/
theorem ConeAtlas.plaque_germ (h : ConeAtlas B) {i : I} {p : P} {u : ℂ → Vec}
    (hi : p ∈ (B.e i).source) (hu : u 0 ≠ 0) (he : point (u 0) = p)
    (ha : AnalyticAt ℂ u 0) (hvar : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), point (u z) = p)
    (hin : ∀ᶠ z in 𝓝 (0 : ℂ), point (u z) ∈ (B.e i).source ∧ point (u z) ∈ K)
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), B.t i (point (u z)) = B.t i p) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z, (B.e i p).2) ∈ K := by
  let f := fun z => (B.e i (point (u z))).1
  have f0 : f 0 = (B.e i p).1 := by simp [f, he]
  have hf : AnalyticAt ℂ f 0 := analyticAt_fst.comp ((h i _ hu (by rwa [he])).comp ha)
  have hmap : 𝓝 (f 0) ≤ map f (𝓝 0) := by
    apply hf.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    apply hvar
    filter_upwards [hc, hin, ht] with z hz hzin hzt
    exact (B.e i).injOn hzin.1 hi (Prod.ext (hz.trans f0) hzt)
  have hm : ∀ᶠ w in map f (𝓝 0), (B.e i).symm (w, (B.e i p).2) ∈ K := by
    apply eventually_map.mpr
    filter_upwards [hin, ht] with z hz hzt
    have hw : (f z, (B.e i p).2) = B.e i (point (u z)) := Prod.ext rfl hzt.symm
    rw [hw, (B.e i).left_inv hz.1]
    exact hz.2
  have ht' : Tendsto (fun z : ℂ => (B.e i p).1 + z) (𝓝 0) (𝓝 (f 0)) := by
    rw [f0]
    simpa using (show Tendsto (@id ℂ) (𝓝 0) (𝓝 0) from tendsto_id).const_add (B.e i p).1
  exact ht'.eventually (hm.filter_mono hmap)

/-- Matching a regular ambient foliation along the discs suffices to
obtain a compact saturated set for its flow boxes. -/
theorem TangentDiscs.regularCompact (ht : TangentDiscs K L) (hc : IsCompact K) (hn : K.Nonempty)
    (hs : K ⊆ U) (hm : MatchesOn F L U) (h : Presents F B)
    (hreg : ∀ y ∈ U, B.atlas.regular y) : B.atlas.RegularCompact K := by
  apply regular_compact_of_plaque_germs hn hc (fun _ hp => hreg _ (hs hp))
  intro p hp i hi
  obtain ⟨u,hu,he,ha,hvar,huk⟩ := ht p hp
  have hsrc : ∀ᶠ z in 𝓝 (0:ℂ), point (u z) ∈ (B.e i).source :=
    ((continuousAt_point hu).comp ha.continuousAt).preimage_mem_nhds
      ((B.e i).open_source.mem_nhds (by rwa [Function.comp_apply, he]))
  apply h.holomorphicBoxes.cone.plaque_germ (i := i) hi hu he ha hvar
    (hsrc.and (huk.mono fun _ hz => hz.2.1))
  rw [← he]
  apply transverse_const
  filter_upwards [huk, hsrc, ha.eventually_analyticAt] with z hz hzi hza
  obtain ⟨hu', hKz, ht'⟩ := hz
  have hF : F.A (u z) ≠ 0 :=
    (h.regular _ hu').mp (by rw [← point_eq hu']; exact hreg _ (hs hKz))
  have htF := ht' (F.A (u z)) hF (hm _ (hs hKz) _ hu' rfl hF)
  obtain ⟨a, _, hd⟩ := h.differential i (u z) hu' hzi
  simpa only [htF, mul_zero] using hd u z _ rfl hza.differentiableAt.hasDerivAt

end Levi.CP2
