import Levi.PencilSideBounds
import Levi.PencilSpatial
import Levi.PencilComparison

/-!
# Uniform lower bounds near arbitrary affine pencil parameters

An omitted point inside one side gives a chart uniformly bounding the
other side for all nearby parameters. A single quadratic subsolution
then controls the actual fiber logarithms on the whole of that side.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped Classical ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {z : ℂ}

theorem PencilSides.uniform_bound (h : PencilSides M) (i : Bool) {a : ℂ}
    (ha : affinePoint (z,a) ∈ h.side (!i)) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 z, ∀ s, omittedPoint t a s ∈ h.side i → ‖s‖ ≤ R := by
  have ho : ∀ᶠ q in 𝓝 (z,a), affinePoint q ∈ h.side (!i) :=
    affinePoint_continuous.continuousAt.preimage_mem_nhds ((h.opened _).mem_nhds ha)
  rw [nhds_prod_eq] at ho
  obtain ⟨u,hu,v,hv,hp⟩ := eventually_prod_iff.mp ho
  have hi : Tendsto (fun s : ℂ => s⁻¹+a) (Bornology.cobounded ℂ) (𝓝 a) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).add_const a
  let Y := {s : ℂ | ¬(s ≠ 0 ∧ v (s⁻¹+a))}
  have hy : Bornology.IsBounded Y := by
    apply Bornology.isBounded_def.mpr
    filter_upwards [Bornology.eventually_ne_cobounded (0:ℂ),hi.eventually hv] with s hs hvs
    exact fun hn => hn ⟨hs,hvs⟩
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hy
  refine ⟨R,?_⟩
  filter_upwards [hu] with t ht s hs
  apply hR
  rintro ⟨hs₀,hv'⟩
  rw [omittedPoint_inverse t a hs₀] at hs
  exact Set.disjoint_left.mp (h.disjoint_other i) hs (hp ht hv')

namespace SolvedPencil

variable (S : SolvedPencil F M)

theorem side_lower (h : PencilSides M) (hc : point ![0,0,1] ∉ M) (i : Bool) {a : ℂ}
    (ha : affinePoint (z,a) ∈ h.side (!i)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 z, t ∉ badParameters F M →
      ∀ s, omittedPoint t a s ∈ h.side i → -C ≤ S.localU a (t,s) := by
  obtain ⟨R,hR⟩ := h.uniform_bound i ha
  have hM : IsClosed M := by rw [← h.boundary i]; exact isClosed_frontier
  have hk := (isCompact_closedBall z 1).prod (isCompact_closedBall (0:ℂ) R)
  have hP : Continuous (fun q : ℂ × ℂ => omittedP F q.1 a q.2) :=
    continuous_iff_continuousAt.mpr fun q =>
      (omittedFamily_holP F a (fun _ => 0) q).continuousAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hP.continuousOn
  refine ⟨R^2 + Real.log (max B 1),?_⟩
  filter_upwards [hR,closedBall_mem_nhds z zero_lt_one] with t hr ht' ht s hs
  let D := omittedPoint t a ⁻¹' h.side i
  have hcont : Continuous (omittedPoint t a) :=
    (omittedPoint_joint a).comp (continuous_const.prodMk continuous_id)
  have ho : IsOpen D := (h.opened i).preimage hcont
  have hout (w : ℂ) (hw : w ∈ D) : omittedPoint t a w ∉ M := by
    change omittedPoint t a w ∈ Mᶜ
    rw [← h.cover_other i]
    exact Or.inl hw
  have hp (w : ℂ) (hw : w ∈ D) : ‖omittedP F t a w‖ ≤ max B 1 :=
    (hB (t,w) ⟨ht',by simpa [mem_closedBall] using hr w hw⟩).trans (le_max_left _ _)
  have hv (w : ℂ) (hw : w ∈ D) := S.local_smooth a ht (hout w hw)
  have he (w : ℂ) (hw : w ∈ D) := S.local_equation a ht (hout w hw) hM (hv w hw)
  have hb (p : ℂ) (hpp : p ∈ frontier D) :
      Tendsto (fun w => S.localU a (t,w)) (𝓝[D] p) atTop := by
    have hm := hcont.frontier_preimage_subset (h.side i) hpp
    rw [h.boundary,mem_preimage] at hm
    exact (S.local_blowup a hc ht hm).mono_left (nhdsWithin_mono _ (fun _ => hout _))
  have hl := cone_log_lower (P := omittedP F t a) (v := fun w => S.localU a (t,w))
    ho (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hr hp hv he hb s hs
  exact le_trans (by linarith only [sq_nonneg ‖s‖]) hl

theorem side_lower_at (h : PencilSides M) (hc : point ![0,0,1] ∉ M) (i : Bool) {a x : ℂ}
    (ha : affinePoint (z,a) ∈ h.side (!i)) (hx : omittedPoint z a x ∈ h.side i) :
    ∃ m : ℝ, ∀ᶠ p in 𝓝[(badParameters F M)ᶜ] z ×ˢ 𝓝 x, m ≤ S.localU a p := by
  obtain ⟨C,hC⟩ := S.side_lower h hc i ha
  have hu : ∀ᶠ p in 𝓝 (z,x), omittedPoint p.1 a p.2 ∈ h.side i :=
    (omittedPoint_joint a).continuousAt.preimage_mem_nhds ((h.opened _).mem_nhds hx)
  rw [nhds_prod_eq] at hu
  refine ⟨-C,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_mem_nhdsWithin.and
      (hC.filter_mono nhdsWithin_le_nhds)),
    hu.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)] with p hp hp'
  exact hp.2 hp.1 p.2 hp'


private theorem affine_side_lower (h : PencilSides M) (hc : point ![0,0,1] ∉ M)
    (i : Bool) {a : ℂ} (ha : affinePoint (z,a) ∈ h.side (!i)) (R : ℝ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 z, t ∉ badParameters F M →
      ∀ w, ‖w‖ ≤ R → affinePoint (t,w) ∈ h.side i → -C ≤ S.U (t,w) := by
  obtain ⟨C,hC⟩ := S.side_lower h hc i ha
  have hu : ∀ᶠ t in 𝓝 z, affinePoint (t,a) ∈ h.side (!i) :=
    (affinePoint_continuous.continuousAt.comp
      (f := fun t => (t,a)) (continuousAt_id.prodMk continuousAt_const)).preimage_mem_nhds
        ((h.opened _).mem_nhds ha)
  refine ⟨C + Real.log ((R + ‖a‖) ^ (d+2)),?_⟩
  filter_upwards [hu,hC] with t hta hl ht w hw hm
  have hn : w ≠ a := fun he => Set.disjoint_left.mp (h.disjoint_other i)
    (show affinePoint (t,a) ∈ h.side i by rwa [← he]) hta
  have hh := hl ht (flipCoord a w) (by rw [flipCoord,omittedPoint_eq t hn]; exact hm)
  have hlog : Real.log ‖flipUnit d a w‖ ≤ Real.log ((R + ‖a‖) ^ (d+2)) := by
    rw [flipUnit,norm_pow]
    have hwa : ‖w-a‖ ≤ R + ‖a‖ := (norm_sub_le w a).trans (add_le_add hw le_rfl)
    exact Real.log_le_log (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (d+2))
      (pow_le_pow_left₀ (norm_nonneg (w-a)) hwa (d+2))
  have he : S.U (t,w) = S.localU a (t,flipCoord a w) - Real.log ‖flipUnit d a w‖ :=
    (S.localU_pull (t := t) a hn).eq_of_nhds
  rw [he]
  linarith only [hh,hlog]

/-- A compact affine window enjoys a single lower bound on all nearby
ordinary fibers. The central parameter may itself be exceptional. -/
theorem affine_lower (h : PencilSides M) (hc : point ![0,0,1] ∉ M)
    (ha : ∀ i, ∃ a : ℂ, affinePoint (z,a) ∈ h.side i) (R : ℝ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 z, t ∉ badParameters F M →
      ∀ w, ‖w‖ ≤ R → affinePoint (t,w) ∉ M → -C ≤ S.U (t,w) := by
  obtain ⟨a,ha'⟩ := ha true
  obtain ⟨b,hb'⟩ := ha false
  obtain ⟨A,hA⟩ := S.affine_side_lower h hc false ha' R
  obtain ⟨B,hB⟩ := S.affine_side_lower h hc true hb' R
  refine ⟨max A B,?_⟩
  filter_upwards [hA,hB] with t htA htB ht w hw hm
  change affinePoint (t,w) ∈ Mᶜ at hm
  rw [← h.cover] at hm
  rcases hm with h₁ | h₂
  · exact (neg_le_neg (le_max_left _ _)).trans (htA ht w hw h₁)
  · exact (neg_le_neg (le_max_right _ _)).trans (htB ht w hw h₂)

theorem affine_local_lower (h : PencilSides M) (hc : point ![0,0,1] ∉ M)
    {p : ℂ × ℂ} (ha : ∀ i, ∃ a : ℂ, affinePoint (p.1,a) ∈ h.side i) :
    ∃ L : ℝ, ∀ᶠ q in 𝓝 p, q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ S.U q := by
  obtain ⟨C,hC⟩ := S.affine_lower h hc ha (‖p.2‖ + 1)
  refine ⟨-C,?_⟩
  filter_upwards [continuousAt_fst.eventually hC,
      continuousAt_snd.norm.eventually (gt_mem_nhds (lt_add_one ‖p.2‖))]
    with q hq hq' ht hm
  exact hq ht q.2 (le_of_lt hq') hm

end SolvedPencil
end Levi.ConePencil
