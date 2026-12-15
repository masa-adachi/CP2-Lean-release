import Levi.ConeRegularity
import Levi.FlatGradient
import Levi.ConeExtract
import Levi.ConeGradLimit
import Levi.ConeSourceLimit
import Levi.PenaltyFatou
import Levi.ManuscriptProgress

/-!
# Proposition 4.2 on the projective plane

The penalized sequence, the interior estimates, all regularity steps,
and the limiting energy bound are proved here or in the imports. No
solvability or compactness hypothesis for an elliptic operator is used.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference
open scoped Manifold ContDiff
variable {I : Type*} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

/-- The nonlinear correction theorem for any Initial with smooth E off K. -/
theorem correction (S : Initial B K) (hk : B.atlas.Witness K)
    (hE : ∀ x ∈ Kᶜ, SmoothScalarAt S.E x) : ∃ u, Corrected S lap grad u := by
  have hc := hk.compact.isClosed
  have ho := cone_isOpen hc
  obtain ⟨A⟩ := penalty_sequence S hk
  obtain ⟨φ,hφ,u,hu,hw⟩ := A.extract flat_gradient hc
  have hs (n : ℕ) (v : Vec) (hv : v ∈ coneOpen K) :
      ContDiffAt ℝ ∞ (A.lifted (φ n)) v := smooth_lift hv.1 (A.smooth _ _)
  have hl := A.lap_limit hc hφ hu hw
  have hG := graph_of_limit ho hs hw hl
  obtain ⟨hu',he⟩ := regular_of_graph (S := S) (u := u) flat_gradient hc hE hG
  have hd := (graph_gradient flat_gradient ho hs hw hl).2
  refine ⟨u,A.corrected hc hφ hu' he ?_ ?_⟩
  · intro x hx
    have hv : liftP x ∈ coneOpen K := ⟨liftP_ne _,by rwa [point_liftP]⟩
    simpa only [ApproxFamily.lifted,Function.comp_apply,point_liftP] using hw.tendsto_at hv
  · intro x hx
    have hv : liftP x ∈ coneOpen K := ⟨liftP_ne _,by rwa [point_liftP]⟩
    simpa only [point_liftP] using grad_tendsto (u := fun n => A.u (φ n))
      hv.1 (fun n => A.smooth _ _) (hu' _ hv.2) (hd.tendsto_at hv)

/-- The glued metric for this normalization, with the actual transverse coverings. -/
def initial (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    Initial B K := (background h).initial h hk (disk_lifting hk) A

theorem initial_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (x : P) (hx : x ∈ Kᶜ) : SmoothScalarAt (initial h hk A).E x := by
  have hs := (background h).smooth_offset h.smoothPull hk (disk_lifting hk) A x hx
  apply descend_smooth
  intro v hv he
  have hr := smooth_lift hv (f := (background h).offset K j χ) (by rwa [he])
  exact (smooth_lift hv (mass_smooth F _)).mul ((contDiffAt_const.mul hr).exp)

theorem proposition_4_2 (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) : ∃ u, Corrected (initial h hk A) lap grad u :=
  correction _ hk (initial_smooth h hk A)

end Levi.CP2.ConeMetric
