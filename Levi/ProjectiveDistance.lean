import Levi.BoxMetric
import Levi.PlaneCutoffs
import Levi.WeightComparison

/-!
# A global logarithmic distance bound

We use the distance between rank-one projectors. Near K the transverse
distance to the trace is at most a local constant times the ambient
distance to K. No smoothness or dimension bound on K is used.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.FlowBox Levi.Transverse
open scoped ComplexConjugate NNReal

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {d : ℕ} {F : Form d}

theorem projector_norm_le_one (x : P) : ‖x.val‖ ≤ 1 := by
  obtain ⟨v,hv,rfl⟩ := mk_surjective x
  change ‖proj v‖ ≤ 1
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have h (k : Fin 3) : ‖v k‖ ^ 2 ≤ weight v :=
    Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [proj,norm_div,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (weight_pos hv),div_le_iff₀ (weight_pos hv)]
  nlinarith only [h i,h j,sq_nonneg (‖v i‖ - ‖v j‖)]

theorem projector_dist_le_two (x y : P) : dist x y ≤ 2 := by
  change dist x.val y.val ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [projector_norm_le_one x,projector_norm_le_one y])

theorem dist_to_set_le_two (hn : K.Nonempty) (x : P) : infDist x K ≤ 2 := by
  obtain ⟨p,hp⟩ := hn
  exact (infDist_le_dist_of_mem hp).trans (projector_dist_le_two x p)

private theorem dist_transfer (h : Presents F B) (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝[Kᶜ] x,
      infDist (B.t i y) (offTrace B K i)ᶜ ≤ L * infDist y K := by
  obtain ⟨L,U,hU,hl⟩ := h.transverse_lip hi
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU ((B.e i).open_source.mem_nhds hi))
  refine ⟨max 1 (L:ℝ),le_max_left _ _,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr))] with y hy
  obtain ⟨p,hp,he⟩ := hk.compact.exists_infDist_eq_dist hk.nonempty y
  have hdy : dist y x < r / 2 := hy
  have hpy : dist y p ≤ dist y x := he ▸ infDist_le_dist_of_mem hx
  have hpx : p ∈ ball x r := by
    apply mem_ball.mpr
    refine (dist_triangle p y x).trans_lt ?_
    rw [dist_comm p y]
    linarith
  have hyx : y ∈ ball x r := mem_ball.mpr (by linarith)
  have hn : B.t i p ∈ (offTrace B K i)ᶜ := fun ht =>
    ((offTrace_iff hk.saturated (hs hpx).2).mp ht) hp
  rw [he]
  exact (infDist_le_dist_of_mem hn).trans
    ((hl.dist_le_mul y (hs hyx).1 p (hs hpx).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

theorem Presents.puncture_control (h : Presents F B) (hk : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝[Kᶜ] x, punctureWeight K y ≤ L * boxDensity B K i y := by
  obtain ⟨L,hL,hb⟩ := dist_transfer h hk hx hi
  have ho := transverse_open_of_witness hk i
  have hu : offTrace B K i ⊆ ball (0:ℂ) 1 := fun _ hz => hz.1
  refine ⟨L,hL,?_⟩
  filter_upwards [hb,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((B.e i).open_source.mem_nhds hi)] with y hy hy' hyi
  have ht := (offTrace_iff hk.saturated hyi).mpr hy'
  have hd := (hk.compact.isClosed.not_mem_iff_infDist_pos hk.nonempty).mp hy'
  have hd' := dist_to_set_le_two hk.nonempty y
  have ht' := (ho.isClosed_compl.not_mem_iff_infDist_pos ⟨_,unit_outside hu⟩).mp (not_not.mpr ht)
  have hb₁ := log_scale_bound ht' hd hd' hL hy
  have h₁ := one_div_pos.mp (inv_log_pos hd hd')
  have h₂ := one_div_pos.mp (inv_log_pos ht' (unit_dist_bound hu _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (density_distance ho hu ht) (zero_le_one.trans hL))
  rw [punctureWeight,punctureWeight,mul_one_div,div_le_div_iff₀ h₁ h₂,one_mul]
  exact hb₁

end Levi.CP2
