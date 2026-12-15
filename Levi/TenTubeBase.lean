import Levi.NineBounds
import Levi.NineWeight

/-!
# Small tubes around a compact set in the projective plane

Add to a lift v a vector of sup norm bounded by r times the Euclidean
length of v. Taking lifts on a compact sphere gives the same projective
tube as taking arbitrary nonzero lifts. Strict displacements lie in its
interior, as is seen by lifting nearby points in one affine chart.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Metric Topology Filter Nine

variable {v b : Vec} {K U : Set P} {r : ℝ}

def row (v : Vec) := tensor (Pi.single 0 1) v

theorem row_ne (hv : v ≠ 0) : row v ≠ 0 :=
  tensor_ne (nonzero_of_coord (i := 0) (by simp)) hv

theorem row_analytic (v : Vec) : AnalyticAt ℂ row v :=
  (analyticAt_tensor _).comp (f := fun w : Vec => ((Pi.single 0 1 : Vec),w))
    (analyticAt_const.prod analyticAt_id)

theorem row_smul (a : ℂ) (v : Vec) : row (a • v) = a • row v := by
  funext i j
  simp only [row,tensor,Pi.smul_apply,smul_eq_mul]
  ring

theorem point_scalar (hv : v ≠ 0) {a : ℂ} (ha : a ≠ 0) : point (a • v) = point v :=
  point_smul hv ha

abbrev UnitLift := sphere (0 : Vec) 1

def displaced (v b : Vec) := v + (len (row v) : ℂ) • b

def thick (K : Set P) (r : ℝ) : Set P :=
  (fun p : UnitLift × Vec => point (displaced p.1.val p.2)) ''
    ((unit ⁻¹' K) ×ˢ closedBall (0 : Vec) r)

theorem thick_small (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ r > 0, IsCompact (thick K r) ∧ thick K r ⊆ U ∧
      ∀ v : UnitLift, unit v ∈ K → ∀ b : Vec, ‖b‖ ≤ r → displaced v.val b ≠ 0 := by
  let S := unit ⁻¹' K
  have hS : IsCompact S := (hc.isClosed.preimage continuous_unit).isCompact
  let f (p : UnitLift × Vec) := displaced p.1.val p.2
  have hf : Continuous f := by
    have h : Continuous row := continuous_iff_continuousAt.mpr fun v => (row_analytic v).continuousAt
    have hv : Continuous (fun p : UnitLift × Vec => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact hv.add ((Complex.continuous_ofReal.comp (continuous_len.comp (h.comp hv))).smul
      continuous_snd)
  have h0 (v : UnitLift) (hv : v ∈ S) :
      ∀ᶠ p in 𝓝 (v,(0:Vec)), f p ≠ 0 ∧ point (f p) ∈ U := by
    have he : f (v,0) = v.val := by simp [f,displaced]
    have hn : f (v,0) ≠ 0 := by rw [he]; exact sphere_ne v.property
    have hu : point (f (v,0)) ∈ U := by
      rw [he,point_eq (sphere_ne v.property)]
      exact hs hv
    exact (hf.continuousAt.eventually_ne hn).and
      (((continuousAt_point hn).comp hf.continuousAt).preimage_mem_nhds (ho.mem_nhds hu))
  obtain ⟨r,hr,H⟩ := compact_tube hS h0
  refine ⟨r,hr,?_,?_,fun v hv b hb => (H v hv b hb).1⟩
  · apply (hS.prod (isCompact_closedBall (0:Vec) r)).image_of_continuousOn
    intro p hp
    exact ((continuousAt_point (H _ hp.1 _ (mem_closedBall_zero_iff.mp hp.2)).1).comp
      (f := f) hf.continuousAt).continuousWithinAt
  · rintro _ ⟨p,hp,rfl⟩
    exact (H _ hp.1 _ (mem_closedBall_zero_iff.mp hp.2)).2

theorem displaced_mem (hv : v ≠ 0) (hk : point v ∈ K)
    (hb : ‖b‖ ≤ r) (hn : displaced v b ≠ 0) :
    point (displaced v b) ∈ thick K r := by
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  have hne := norm_ne_zero_iff.mpr hv
  have hcn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hne)
  have hnorm : ‖c‖ = ‖v‖⁻¹ := by
    rw [show c = (‖v‖ : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have ha : c • v ∈ sphere (0:Vec) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,hnorm,inv_mul_cancel₀ hne]
  refine ⟨(⟨c • v,ha⟩,b),⟨?_,mem_closedBall_zero_iff.mpr hb⟩,?_⟩
  · change mk (c • v) (sphere_ne ha) ∈ K
    rwa [← point_eq (sphere_ne ha),point_scalar hv hcn]
  · change point (displaced (c • v) b) = _
    have he : displaced (c • v) b = c • displaced v b := by
      rw [displaced,displaced,smul_add,smul_smul,row_smul,len_smul,hnorm,Complex.ofReal_mul,
        Complex.ofReal_inv]
    rw [he,point_scalar hn hcn]

private theorem local_section (hv : v ≠ 0) :
    ∃ s : P → Vec, s (point v) = v ∧ ContinuousAt s (point v) ∧
      ∀ᶠ x in 𝓝 (point v), s x ≠ 0 ∧ point (s x) = x := by
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have hm : (point v).val i i ≠ 0 := by rw [point_eq hv]; exact proj_diag_ne.mpr hi
  refine ⟨fun x => v i • lift i x,?_,continuousAt_const.smul (continuousAt_lift hm),?_⟩
  · funext j
    change (v i • lift i (point v)) j = v j
    rw [Pi.smul_apply,smul_eq_mul,point_eq hv,lift_mk,mul_div_cancel₀ _ hi]
  · filter_upwards [(continuous_entry i i).continuousAt.eventually_ne hm] with x hx
    refine ⟨smul_ne_zero hi (lift_ne hx),?_⟩
    rw [point_scalar (lift_ne hx) hi,point_eq (lift_ne hx),mk_lift hx]

theorem displaced_interior (hv : v ≠ 0) (hk : point v ∈ K)
    (hb : ‖b‖ < r) (hn : displaced v b ≠ 0) :
    point (displaced v b) ∈ interior (thick K r) := by
  obtain ⟨s,he,hc,hs⟩ := local_section hn
  let a : ℂ := len (row v)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (len_pos (row_ne hv)).ne'
  let d := fun x => a⁻¹ • (s x - v)
  have hd : ContinuousAt d (point (displaced v b)) := continuousAt_const.smul (hc.sub_const _)
  have h0 : d (point (displaced v b)) = b := by
    change a⁻¹ • (s _ - v) = b
    rw [he,displaced,add_sub_cancel_left,inv_smul_smul₀ ha]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hs,hd.norm.tendsto.eventually_lt_const (by rw [h0]; exact hb :
    ‖d (point (displaced v b))‖ < r)] with x hx hx'
  have heq : displaced v (d x) = s x := by
    change v + a • a⁻¹ • (s x - v) = s x
    rw [smul_inv_smul₀ ha,add_sub_cancel]
  have hm := displaced_mem hv hk hx'.le (by rw [heq]; exact hx.1)
  rwa [heq,hx.2] at hm

end Levi.CP2.Ten
