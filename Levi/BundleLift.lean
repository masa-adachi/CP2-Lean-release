import Levi.BundleGlue
import Levi.BundleComparison
import Levi.BundleLeaf
import Levi.BundleCombine

/-! # The global lift and both estimates in equation (6.6) -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

def liftedEta (h : Presents F B) (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ) (u : P → ℝ) :=
  combine B j χ (plaques h K j χ u)

theorem lifted_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    SmoothOff K (liftedEta h K j χ u) :=
  combine_smooth h A fun _ _ hi hx => h.weight_pull_box hi
    ((background h).smooth_corrected_error h hk (disk_lifting hk) A hu hi hx)

theorem lifted_local (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∀ᶠ y in 𝓝 x, ∀ v : Vec, v ≠ 0 → point v = y → y ∈ Kᶜ →
      liftedEta h K j χ u v = pull (box B i) (eta (plaques h K j χ u i) (blend B j χ i)) v := by
  filter_upwards [eventually_nhdsSet_iff_forall.mp A.sum x hx,(B.e i).open_source.eventually_mem hi]
    with y hy hi' v hv he hy'
  subst y
  exact combine_eq h A hv hi' hy (fun _ _ ht hw => leaf_agree h hk A hu ht hw hy')

theorem lifted_bounds (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    LiftBounds B K (plaques h K j χ u) (size (liftedEta h K j χ u)) (dSize (liftedEta h K j χ u)) := by
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  have hb : ContDiffAt ℝ 1 (blend B j χ i) (B.e i x) := (blend_smooth h A hi).of_le (by simp)
  have hq := (background h).plaque_regular h hk A hu hi
  have hreg : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      ContDiffAt ℝ 1 (eta (plaques h K j χ u i) (blend B j χ i)) z := by
    filter_upwards [hq,eventually_nhdsWithin_of_eventually_nhds (hb.eventually (by simp))]
      with z h1 h2
    exact eta_smooth h1 h2
  obtain ⟨G,H,hG,hH,hη⟩ := eta_lift (plaques h K j χ u i) hb
  have hh := pull_comparison h hk hi (combine_equivariant h A _) (lifted_smooth h hk A hu)
    (lifted_local h hk A hu hx hi) hreg
  rw [hη] at hh
  exact ⟨i,hi,G,H,hG,hH,hh⟩

theorem global_6_6 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    let a := liftedEta h K j χ u
    Integrable (fun y : Domain K =>
      (1 + (initial h hk A).E y.val) * size a y.val ^ 2 + dSize a y.val ^ 2) (vol K) := by
  have he := combine_equivariant h A (plaques h K j χ u)
  have hs := lifted_smooth h hk A hu
  exact equation_6_6 h hk A hu (size_cont hk.compact.isClosed he hs)
    (dSize_cont hk.compact.isClosed he hs) (lifted_bounds h hk A hu)

end Levi.CP2.Bundle
