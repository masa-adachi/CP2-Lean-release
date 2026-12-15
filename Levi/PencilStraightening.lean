import Levi.PencilBoundary
import Levi.PencilExistence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# From boundary coordinates to the collar construction

In an oriented straightening coordinate s the profile is
log |s'| − log (2 Im s) − log |P|. Its Laplacian satisfies the reduced
curvature equation, and the height Im s is harmonic. Both functions
need only be given near the boundary. A smooth cutoff extends them
through the compact core.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex Levi.Transverse
open scoped ContDiff

variable {D K : Set ℂ} {P s : ℂ → ℂ} {g y : ℂ → ℝ} {w : ℂ}

/-- The reduced logarithm of the pullback of the half-plane metric. -/
def straightProfile (s P : ℂ → ℂ) (w : ℂ) : ℝ :=
  Real.log ‖deriv s w‖ - logHeight (s w) - Real.log ‖P w‖

theorem straightProfile_equation (hs : AnalyticAt ℂ s w) (hy : 0 < (s w).im)
    (hn : deriv s w ≠ 0) (hp : AnalyticAt ℂ P w) (hq : P w ≠ 0) :
    ContDiffAt ℝ ∞ (straightProfile s P) w ∧
    planarLap (straightProfile s P) w = 4 * ‖P w‖^2 * Real.exp (2 * straightProfile s P w) := by
  have h₀ : 0 < height (s w) := abs_pos.mpr hy.ne'
  have h₁ : ContDiffAt ℝ ∞ (fun z => Real.log ‖deriv s z‖) w :=
    ((hs.deriv.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have h₂ : ContDiffAt ℝ ∞ (fun z => Real.log ‖P z‖) w :=
    ((hp.contDiffAt.restrict_scalars ℝ).norm ℂ hq).log (norm_ne_zero_iff.mpr hq)
  have hl := logHeight_smooth h₀
  have hm : ContDiffAt ℝ ∞ (logHeight ∘ s) w := hl.comp w (hs.contDiffAt.restrict_scalars ℝ)
  refine ⟨(h₁.sub hm).sub h₂, ?_⟩
  change planarLap (fun z => Real.log ‖deriv s z‖ - (logHeight ∘ s) z - Real.log ‖P z‖) w = _
  rw [planarLap_sub (h₁.sub hm) h₂, planarLap_log_norm hp hq, planarLap_sub h₁ hm,
    planarLap_log_norm hs.deriv hn, Levi.CP2.ConeMetric.lap_comp
      (hl.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hs, logHeight_lap h₀,
    straightProfile,logHeight,two_mul,Real.exp_add,Real.exp_sub,Real.exp_sub,
    Real.exp_log (norm_pos_iff.mpr hq), Real.exp_log (norm_pos_iff.mpr hn),
    Real.exp_log (by positivity)]
  have hp' := norm_ne_zero_iff.mpr hq
  field_simp
  ring

private theorem straight_harmonic (hs : AnalyticAt ℂ s w) :
    ContDiffAt ℝ ∞ (fun z => (s z).im) w ∧ planarLap (fun z => (s z).im) w = 0 := by
  refine ⟨imCLM.contDiff.contDiffAt.comp w (hs.contDiffAt.restrict_scalars ℝ),?_⟩
  have he : (fun z => (s z).im) = (fun z => ((-I) * s z).re) := by
    funext z
    simp
  rw [he]
  exact planarLap_re (analyticAt_const.mul hs)

/-- A cutoff vanishing near K and equal to one off a slightly larger
compact set contained in D. -/
private theorem core_cutoff (ho : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ (L : Set ℂ) (χ : ℂ → ℝ), IsCompact L ∧ L ⊆ D ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 0) ∧ ∀ x ∉ L, χ x = 1 := by
  refine hk.induction_on (p := fun S =>
    ∃ (L : Set ℂ) (χ : ℂ → ℝ), IsCompact L ∧ L ⊆ D ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 0) ∧ ∀ x ∉ L, χ x = 1)
    ⟨∅,fun _ => 1,isCompact_empty,empty_subset _,contDiff_const,by simp,by simp⟩ ?_ ?_ ?_
  · rintro A B h ⟨L,χ,hL,hD,hc,h₀,h₁⟩
    exact ⟨L,χ,hL,hD,hc,fun x hx => h₀ x (h hx),h₁⟩
  · rintro A B ⟨L,χ,hL,hD,hc,h₀,h₁⟩ ⟨M,ψ,hM,hE,hd,h₂,h₃⟩
    refine ⟨L ∪ M,fun z => χ z * ψ z,hL.union hM,union_subset hD hE,hc.mul hd,?_,?_⟩
    · rintro x (hx | hx)
      · filter_upwards [h₀ x hx] with y hy using by simp [hy]
      · filter_upwards [h₂ x hx] with y hy using by simp [hy]
    · intro x hx
      change χ x * ψ x = 1
      rw [h₁ x (fun h => hx (.inl h)),h₃ x (fun h => hx (.inr h)),one_mul]
  · intro x hx
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hi hx))
    let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨ball x b.rIn,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ b.rIn_pos),
      closedBall x r, fun z => 1 - b z, isCompact_closedBall x r,hs,
      contDiff_const.sub b.contDiff,?_,?_⟩
    · intro z hz
      filter_upwards [b.eventuallyEq_one_of_mem_ball hz] with y hy
      exact sub_eq_zero.mpr hy.symm
    · intro z hz
      exact sub_eq_self.mpr (b.zero_of_le_dist (le_of_not_ge hz))

/-- The profiles need agree with a straightening only outside a compact core.
Different boundary components may have different local coordinates. -/
structure StraightCollar (D : Set ℂ) (P : ℂ → ℂ) (g y : ℂ → ℝ) where
  K : Set ℂ
  compact : IsCompact K
  inside : K ⊆ D
  trace : ∀ p ∈ frontier D, Tendsto y (𝓝[D] p) (𝓝 0)
  localForm : ∀ w ∈ D, w ∉ K → ∃ s : ℂ → ℂ,
    AnalyticAt ℂ s w ∧ 0 < (s w).im ∧ deriv s w ≠ 0 ∧ P w ≠ 0 ∧
    (y =ᶠ[𝓝 w] fun z => (s z).im) ∧ (g =ᶠ[𝓝 w] straightProfile s P)

namespace StraightCollar

variable (C : StraightCollar D P g y)

private theorem on_collar (hp : ∀ z ∈ D, AnalyticAt ℂ P z) (hw : w ∈ D) (hk : w ∉ C.K) :
    ContDiffAt ℝ ∞ g w ∧ planarLap g w = 4 * ‖P w‖^2 * Real.exp (2 * g w) ∧
      ContDiffAt ℝ ∞ y w ∧ planarLap y w = 0 ∧ 0 < y w := by
  obtain ⟨s,hs,hy,hn,hq,he,hg⟩ := C.localForm w hw hk
  obtain ⟨h₁,h₂⟩ := straightProfile_equation hs hy hn (hp w hw) hq
  obtain ⟨h₃,h₄⟩ := straight_harmonic hs
  refine ⟨h₁.congr_of_eventuallyEq hg,?_,h₃.congr_of_eventuallyEq he,?_,?_⟩
  · rw [planarLap_congr hg,hg.eq_of_nhds,h₂]
  · rw [planarLap_congr he,h₄]
  · rw [he.eq_of_nhds]
    exact hy

include C in
/-- Extend both profiles through the core, preserving their germs at
every boundary point. -/
theorem extend (ho : IsOpen D) (hp : ∀ z ∈ D, AnalyticAt ℂ P z) :
    ∃ G : ℂ → ℝ, ∃ B : ConeCollar D P G, ∀ p ∈ frontier D,
      (G =ᶠ[𝓝 p] g) ∧ (B.y =ᶠ[𝓝 p] y) := by
  obtain ⟨L,χ,hL,hD,hχ,h₀,h₁⟩ := core_cutoff ho C.compact C.inside
  let G := fun z => χ z * g z
  let Y := fun z => (χ z)^2 * y z + (1 - χ z)^2
  have hcore (w) (hw : w ∈ C.K) : (G =ᶠ[𝓝 w] fun _ => 0) ∧ (Y =ᶠ[𝓝 w] fun _ => 1) := by
    constructor <;> filter_upwards [h₀ _ hw] with z hz <;> simp [G,Y,hz]
  have he (w) (hw : w ∉ L) : (G =ᶠ[𝓝 w] g) ∧ (Y =ᶠ[𝓝 w] y) := by
    have h : ∀ᶠ z in 𝓝 w, χ z = 1 :=
      (eventually_mem_set.mpr (hL.isClosed.isOpen_compl.mem_nhds hw)).mono h₁
    constructor <;> filter_upwards [h] with z hz <;> simp [G,Y,hz]
  have hK (w) (hw : w ∉ L) : w ∉ C.K :=
    fun hk => zero_ne_one (((h₀ w hk).self_of_nhds).symm.trans (h₁ w hw))
  have hfront (p) (hp : p ∈ frontier D) : p ∉ L := by
    rw [ho.frontier_eq] at hp
    exact fun h => hp.2 (hD h)
  have hy (w) (hw : w ∈ D) : ContDiffAt ℝ ∞ Y w ∧ 0 < Y w := by
    by_cases hk : w ∈ C.K
    · have h := (hcore w hk).2
      exact ⟨contDiffAt_const.congr_of_eventuallyEq h,by rw [h.eq_of_nhds]; exact one_pos⟩
    obtain ⟨_,_,hs,_,ht⟩ := C.on_collar hp hw hk
    refine ⟨((hχ.contDiffAt.pow 2).mul hs).add ((contDiffAt_const.sub hχ.contDiffAt).pow 2),?_⟩
    by_cases hn : χ w = 0
    · simp [Y,hn]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hn) ht) (sq_nonneg _)
  refine ⟨G,⟨L,hL,hD,?_,?_,Y,fun w hw => (hy w hw).2,
    fun w hw => (hy w hw).1.continuousAt.continuousWithinAt,
    fun w hw _ => (hy w hw).1,?_,?_⟩,fun p h => he p (hfront p h)⟩
  · intro w hw
    by_cases hk : w ∈ C.K
    · exact contDiffAt_const.congr_of_eventuallyEq (hcore w hk).1
    exact hχ.contDiffAt.mul (C.on_collar hp hw hk).1
  · intro w hw hk
    rw [planarLap_congr (he w hk).1,(he w hk).1.eq_of_nhds]
    exact (C.on_collar hp hw (hK w hk)).2.1
  · intro w hw hk
    rw [planarLap_congr (he w hk).2]
    exact (C.on_collar hp hw (hK w hk)).2.2.2.1
  · intro p h
    exact (C.trace p h).congr' ((he p (hfront p h)).2.symm.filter_mono nhdsWithin_le_nhds)

include C in
/-- Solve the reduced curvature equation directly from boundary coordinates. -/
theorem solve (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : ∀ z ∈ D, AnalyticAt ℂ P z) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ frontier D, ∀ᶠ z in 𝓝[D] p, |H z - g z| ≤ b * y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D := by
  obtain ⟨G,B,he⟩ := C.extend ho hp
  obtain ⟨H,hH,⟨b,hb',hc⟩,_⟩ := B.solve_unconditional ho hb
    (fun w hw => (hp w hw).contDiffAt.restrict_scalars ℝ)
  have hs : ReducedSolution D P g H := by
    refine ⟨hH.smooth,hH.equation,fun p h => ?_⟩
    apply (hH.trace p h).congr'
    filter_upwards [(he p h).1.filter_mono (nhdsWithin_le_nhds (s := D))] with z hz
    rw [hz]
  refine ⟨H,hs,⟨b,hb',?_⟩,fun J hJ => hs.unique hJ ho hb⟩
  intro p h
  filter_upwards [self_mem_nhdsWithin,(he p h).1.filter_mono nhdsWithin_le_nhds,
    (he p h).2.filter_mono nhdsWithin_le_nhds] with z hz h₁ h₂
  rw [← h₁, ← h₂]
  exact hc z hz

end StraightCollar
end Levi.ConePencil
