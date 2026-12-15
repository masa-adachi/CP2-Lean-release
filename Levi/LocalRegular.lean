import Levi.DirectionAgreement

/-!
# Regularity on an open set of matching projective directions

Choose a dual chart containing the local direction. On its preimage
the corresponding coefficient of the form can vanish only where the
whole form vanishes. Reduction excludes such a zero by the scalar
accumulation argument.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

theorem MatchesOn.regular {d : ℕ} {F : Form d} {I : Type} {B : Boxes P I}
    {U : Set P} {L : P → P} (hm : MatchesOn F L U) (ho : IsOpen U)
    (hl : ∀ y ∈ U, LineAt L y) (h : Presents F B) (hr : F.Reduced) :
    ∀ y ∈ U, B.atlas.regular y := by
  intro y hy
  obtain ⟨i,hi⟩ := chart_cover y
  obtain ⟨j,hj⟩ := chart_cover (L y)
  have ht : Tendsto (chart i).symm (𝓝 (chart i y)) (𝓝 y) := by
    simpa only [(chart i).left_inv hi] using
      ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto
  let g := fun z : D₂ => F.A (rep i z) j
  have hd : Differentiable ℂ g := fun z =>
    (F.entire j _).comp z (rep_analytic i z).differentiableAt
  have hn : g (chart i y) ≠ 0 := by
    apply h.multiplier_ne (i := i) hr (Eventually.of_forall hd)
    filter_upwards [ht.eventually (ho.eventually_mem hy),
      ht.eventually ((hl y hy).2.1.tendsto.eventually ((chart j).open_source.eventually_mem hj))]
      with z hz hjz hzero
    apply Form.affinePair_zero_iff.mpr
    by_contra hne
    have he := hm _ hz _ (rep_ne i z) (point_eq (rep_ne i z)) hne
    rw [← he,point_eq hne] at hjz
    exact (chart_mem_iff hne).mp hjz hzero
  rw [← (chart i).left_inv hi]
  apply (h.regular (rep i (chart i y)) (rep_ne i _)).mpr
  exact nonzero_of_coord hn

end Levi.CP2
