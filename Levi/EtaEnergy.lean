import Levi.FSDivergence
import Levi.FSCorrection
import Levi.LocalEta

/-!
# Equation (6.6) in a local splitting

For a C¹ choice of dz + b dt, antisymmetrize the real derivative
of the concrete complex-valued covector. The norms are coordinate
operator norms. The weight is the actual global weight in the box.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Transverse.Plaque
open scoped Manifold ContDiff
variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
    {u : P → ℝ} {i : I} {x : P} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

private theorem bilinear_cost {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : X} {V : Set X} {m : X → ℝ} {a : X → X →L[ℝ] Y}
    (hm : ContinuousWithinAt m V z) (ha : ContDiffAt ℝ 1 a z) :
    ContinuousWithinAt (fun w => (m w * ‖a w‖)^2 +
      ‖fderiv ℝ a w - (fderiv ℝ a w).flip‖^2) V z := by
  have hd := (ha.fderiv_right (m := 0) (by simp)).continuousAt
  have hf : ContinuousAt (fun w => (fderiv ℝ a w).flip) z :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X Y).continuous.continuousAt.comp hd
  exact ((hm.mul ha.continuousAt.norm.continuousWithinAt).pow 2).add
    ((hd.sub hf).norm.continuousWithinAt.pow 2)

set_option maxHeartbeats 1000000 in
theorem local_6_6 (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap grad u) (hx : x ∈ K) (hi : x ∈ (B.e i).source)
    {b : PlanePair → ℂ} (hb : ContDiffAt ℝ 1 b (B.e i x)) :
    let q := (background h).plaqueQ K j χ i u
    let m := fun z => (initial h hk A).rootWeight ((B.e i).symm z)
    ∃ V ∈ 𝓝 (B.e i x), IsOpen V ∧ V ⊆ (B.e i).target ∧
      IntegrableOn (fun z => (m z * ‖eta q b z‖)^2 + ‖etaExterior q b z‖^2)
        (domain (offTrace B K i) V) volume := by
  let q := (background h).plaqueQ K j χ i u
  let m := fun z => (initial h hk A).rootWeight ((B.e i).symm z)
  let Ω := offTrace B K i
  obtain ⟨U,hU,hc,ht,h₁,h₂⟩ :=
    (background h).local_energies h hk A hu gradient (divergence h) x hx i hi
  have hg := plaqueMajorant_integrable hc h₁ (h₂ (1,0) rfl) (h₂ (Complex.I,0) rfl)
  obtain ⟨G,H,hG,hH,hη⟩ := eta_lift q hb
  obtain ⟨M,hM⟩ := (background h).upper_weight hk A hx hi
  have hq : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' Ω] (B.e i x), ContDiffAt ℝ 2 q z :=
    (background h).plaque_regular h hk A hu hi
  obtain ⟨L,_,hL⟩ := plaqueLift_bound (m := m) hG hH hq hM
  rw [← hη] at hL
  obtain ⟨V,hV,ho,hVx⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem
    (hb.eventually (by simp)) (eventually_nhdsWithin_iff.mp (hq.and hL))))
  have htar : V ⊆ (B.e i).target := fun _ hz => ht (hV hz).1
  have hm := (open_domain (transverse_open_of_witness hk i) ho).measurableSet
  have hs : domain Ω V ⊆ domain Ω U := fun _ hz => ⟨(hV hz.1).1,hz.2⟩
  have hmap : MapsTo (B.e i).symm (domain Ω V) Kᶜ := by
    intro z hz
    apply (offTrace_iff hk.saturated ((B.e i).map_target (htar hz.1))).mp
    rw [show B.t i ((B.e i).symm z) = z.2 from congrArg Prod.snd ((B.e i).right_inv (htar hz.1))]
    exact hz.2
  have hm' : ContinuousOn m (domain Ω V) :=
    ((continuousOn_const.add (initial h hk A).continuous).sqrt).comp
      ((B.e i).continuousOn_symm.mono fun _ hz => htar hz.1) hmap
  have hc' : ContinuousOn (fun z => (m z * ‖eta q b z‖)^2 + ‖etaExterior q b z‖^2)
      (domain Ω V) := by
    intro z hz
    exact bilinear_cost (hm' z hz) (eta_smooth ((hV hz.1).2.2 hz.2).1 ((hV hz.1).2.1))
  refine ⟨V,ho.mem_nhds hVx,ho,htar,?_⟩
  apply (((hg.mono_set hs).integrable.const_mul L).const_mul 4).mono'
    (hc'.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have he := pow_le_pow_left₀ (norm_nonneg (etaExterior q b z)) (etaExterior_le q b z) 2
  have hcost := ((hV hz.1).2.2 hz.2).2
  change (m z * ‖eta q b z‖)^2 + ‖etaExterior q b z‖^2 ≤ 4 * (L * plaqueMajorant Ω q z)
  nlinarith only [he,hcost,sq_nonneg (m z * ‖eta q b z‖)]

end Levi.CP2.ConeMetric
