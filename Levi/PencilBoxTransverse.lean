import Levi.PencilRealBoxes

/-! # The transverse derivative on a lifted plaque chart -/

namespace Levi.ConePencil.RealBox
open Levi.CP2

variable {d : ℕ} {F : Form d} {M : Set P}

/-- At a regular point, an immersed complex plaque spans the tangent
plane together with its radial direction. The transverse direction of
the chart is therefore detected by the form. -/
theorem transverse_nonzero (D : RealBox F M) {p : ℂ × ℂ} (hp : p ∈ D.source)
    (hr : F.A (D.L p) ≠ 0) : pairing F (D.L p) (fderiv ℂ D.L p (1,0)) ≠ 0 := by
  intro hz
  have ht : tangentLine F (D.L p) (fderiv ℂ D.L p (1,0)) = 0 :=
    (tangentLine_apply _ _ _).trans hz
  obtain ⟨a,b,he⟩ := (D.frame hp hr).span ht
  rw [D.leaf_deriv hp] at he
  have h := D.immersion p hp ((1,0) - b • ((0,1) : ℂ × ℂ)) a (by
    rw [map_sub,map_smul,← he,add_sub_cancel_right])
  exact one_ne_zero (α := ℂ) (by simpa using congrArg Prod.fst h)

open Filter Topology

/-- Immersion modulo the radial direction gives a local inverse in
projective coordinates. In particular, the point over the center of
this germ has no other lifts nearby in the same chart. -/
theorem point_injective (D : RealBox F M) {p : ℂ × ℂ} (hp : p ∈ D.source) :
    ∀ᶠ q in 𝓝 p, point (D.L q) = point (D.L p) → q = p := by
  obtain ⟨i,hi⟩ := chart_cover (point (D.L p))
  have hn := D.nonzero p hp
  have hv : D.L p i ≠ 0 := (chart_mem_iff (i := i) hn).mp (by rwa [← point_eq hn])
  let f := (chart i ∘ point) ∘ D.L
  have hc := ConeMetric.chart_point hn hi
  have ha : AnalyticAt ℂ f p := hc.comp (D.hol p hp)
  have hj : Function.Injective (fderiv ℂ f p).toLinearMap := by
    suffices ∀ v, fderiv ℂ f p v = 0 → v = 0 by
      intro x y h
      exact sub_eq_zero.mp (this _ (by rw [map_sub]; exact sub_eq_zero.mpr h))
    intro v he
    rw [show f = _ from rfl,fderiv_comp p hc.differentiableAt (D.hol p hp).differentiableAt,
      ContinuousLinearMap.comp_apply] at he
    have h := Bundle.chart_variation hn hi (fderiv ℂ D.L p v)
    rw [he,map_zero,smul_zero,zero_add] at h
    apply D.immersion p hp v ((fderiv ℂ D.L p v) i / D.L p i)
    exact h.trans (by
      conv_rhs => rhs; rw [Bundle.chart_normalize hn hi]
      rw [smul_smul,div_mul_cancel₀ _ hv])
  let A := (LinearEquiv.ofBijective (fderiv ℂ f p).toLinearMap
    ⟨hj,LinearMap.surjective_of_injective hj⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (A : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) p := ha.hasStrictFDerivAt
  let e := hs.toPartialHomeomorph f
  have hsrc : p ∈ e.source := hs.mem_toPartialHomeomorph_source
  filter_upwards [e.open_source.mem_nhds hsrc] with q hq h
  exact e.injOn hq hsrc (congrArg (chart i) h)

end Levi.ConePencil.RealBox
