import Levi.InteriorBounds

/-!
# Identifying the smooth limit of the interior jets

Only the tail is smooth on a given neighborhood. Local uniform convergence
of the next jet identifies the derivative of the preceding one, one order
at a time, also at points outside the domain of all early solutions.
-/

noncomputable section
namespace Levi.Dirichlet
open Filter Set Topology Metric
open scoped ContDiff

variable {U : Set Plane4} {f : ℕ → Plane4 → ℝ}

def JetLimits (U : Set Plane4) (f : ℕ → Plane4 → ℝ) :=
  ∀ k : ℕ, ∃ p : Plane4 → Covariant k, ContinuousOn p U ∧
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) p atTop U ∧
    ∀ x ∈ U, Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) atTop (𝓝 (p x))

theorem JetLimits.pointwise (hp : JetLimits U f) {x : Plane4} (hx : x ∈ U) :
    ∃ a, Tendsto (fun n => f n x) atTop (𝓝 a) := by
  obtain ⟨p,_,_,ht⟩ := hp 0
  exact ⟨(p x).curry0,((continuousMultilinearCurryFin0 ℝ Plane4 ℝ).continuous.tendsto
    (p x)).comp (ht x hx)⟩

theorem JetLimits.smooth (hp : JetLimits U f) (ho : IsOpen U) (hb : InteriorBounds U f)
    {u : Plane4 → ℝ} (hu : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ContDiffOn ℝ ∞ u U ∧
    ∀ k : ℕ, ∀ x ∈ U, Tendsto (fun n => iteratedFDeriv ℝ k (f n) x)
      atTop (𝓝 (iteratedFDeriv ℝ k u x)) := by
  choose p hc ht hs using hp
  have he : HasFTaylorSeriesUpToOn ∞ u
      (fun x => (fun k => p k x : FormalMultilinearSeries ℝ Plane4 ℝ)) U := by
    refine ⟨fun x hx => ?_,fun k _ x hx => ?_,fun k _ => hc k⟩
    · exact tendsto_nhds_unique
        (((continuousMultilinearCurryFin0 ℝ Plane4 ℝ).continuous.tendsto
          (p 0 x)).comp (hs 0 x hx)) (hu x hx)
    · have ht' := tendstoLocallyUniformlyOn_iff_filter.mp (ht (k+1)) x hx
      rw [ho.nhdsWithin_eq hx] at ht'
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane4) ℝ
      have hx' := e.isometry.uniformContinuous.comp_tendstoUniformlyOnFilter ht'
      apply HasFDerivAt.hasFDerivWithinAt
      refine hasFDerivAt_of_tendstoUniformlyOnFilter
        (f := fun n => iteratedFDeriv ℝ k (f n)) hx' ?_
        (eventually_of_mem (ho.mem_nhds hx) (fun y hy => hs k y hy))
      obtain ⟨r,hr,C,_,hn⟩ := hb x hx k
      refine eventually_prod_iff.mpr ⟨_,hn,fun y => y ∈ ball x r,ball_mem_nhds _ hr,?_⟩
      intro n h y hy
      change HasFDerivAt (iteratedFDeriv ℝ k (f n)) (e (iteratedFDeriv ℝ (k+1) (f n) y)) y
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
      rw [show e _ = _ from e.apply_symm_apply _]
      exact (smooth_derivative k (h y hy).1).hasFDerivAt
  refine ⟨he.contDiffOn,fun k x hx => ?_⟩
  have he' : p k x = iteratedFDeriv ℝ k u x :=
    (he.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (m := k) (by exact WithTop.coe_le_coe.mpr le_top) ho.uniqueDiffOn hx).trans
      (iteratedFDerivWithin_of_isOpen k ho hx)
  rw [← he']
  exact hs k x hx

end Levi.Dirichlet
