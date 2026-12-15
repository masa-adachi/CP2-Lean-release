import Levi.TenDefs
import Levi.TenTubeBase

/-!
# Geometric charts for the pseudoconcave neighborhood

Each analytic disk germ is normalized on a closed unit disk, with
strict margins on the lift and on its image in the prescribed chart.
A compact neighborhood of the boundary circle inside the given set
then also contains the boundaries of all small translated disks.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

variable {C V : Set P} {x : P}

/-- Strict room both in the lift and in the target chart. -/
private def room (V : Set P) : Set Vec :=
  {v | 1/2 < ‖v‖ ∧ ‖v‖ < 2 ∧ point v ∈ interior V}

private theorem room_open (V : Set P) : IsOpen (room V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨h₁,h₂,h₃⟩
  have hn : v ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) h₁)
  exact ((continuous_norm.tendsto v).eventually_const_lt h₁).and
    (((continuous_norm.tendsto v).eventually_lt_const h₂).and
      ((continuousAt_point hn).preimage_mem_nhds (isOpen_interior.mem_nhds h₃)))

/-- Shrink the domain and normalize the lift by constant complex scalars. -/
private theorem shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → Vec} (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (hv : V ∈ 𝓝 (point (u 0))) {P : E → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ z : E, ‖z‖ ≤ 1 →
      DifferentiableAt ℂ (fun y => a • u (b • y)) z ∧
      a • u (b • z) ∈ room V ∧ u (b • z) ≠ 0 ∧ P (b • z) := by
  let a : ℂ := (‖u 0‖ : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  have he : ‖a • u 0‖ = 1 := by
    rw [norm_smul,show a = (‖u 0‖ : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hm : a • u 0 ∈ room V := by
    refine ⟨by rw [he]; norm_num,by rw [he]; norm_num,?_⟩
    rw [point_scalar hn ha]
    exact mem_interior_iff_mem_nhds.mpr hv
  have h : ∀ᶠ z in 𝓝 (0 : E), a • u z ∈ room V :=
    (continuousAt_const.smul hu.continuousAt).preimage_mem_nhds ((room_open V).mem_nhds hm)
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hu.eventually_analyticAt.and (h.and ((hu.continuousAt.eventually_ne hn).and hp)))
  refine ⟨a,(r:ℂ),ha,Complex.ofReal_ne_zero.mpr hr.ne',?_⟩
  intro z hz
  have hz' : (r:ℂ) • z ∈ closedBall (0:E) r := by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  obtain ⟨hd,h'⟩ := ht hz'
  exact ⟨((analyticAt_const (v := a)).smul (hd.comp (f := fun y : E => (r:ℂ) • y)
    (analyticAt_const.smul analyticAt_id))).differentiableAt,h'⟩

/-- An interior point has an affine bidisk exhausting its germ even after
decreasing the radius by half. -/
theorem bidisk (hx : x ∈ interior C) (hv : V ∈ 𝓝 x) :
    ∃ w : D₂ → Vec, Nice V w ∧ (∀ z, ‖z‖ ≤ 1 → point (w z) ∈ C) ∧
      ∀ᶠ y in 𝓝 x, ∃ z : D₂, ‖z‖ ≤ 1/2 ∧ point (w z) = y := by
  obtain ⟨i,hi⟩ := chart_cover x
  let u (z : D₂) := rep i (chart i x + z)
  have hu : AnalyticAt ℂ u 0 := (rep_analytic _ _).comp (analyticAt_const.add analyticAt_id)
  have hn : u 0 ≠ 0 := rep_ne _ _
  have he : point (u 0) = x := by
    rw [point_eq hn]
    change (chart i).symm (chart i x + 0) = x
    rw [add_zero,(chart i).left_inv hi]
  have hc : ∀ᶠ z in 𝓝 (0:D₂), point (u z) ∈ C :=
    ((continuousAt_point hn).comp hu.continuousAt).preimage_mem_nhds
      (show C ∈ 𝓝 (point (u 0)) from he.symm ▸ mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨a,b,ha,hb,hd⟩ := shrink hu hn (he.symm ▸ hv) hc
  refine ⟨fun y => a • u (b • y),?_,?_,?_⟩
  · intro z hz
    obtain ⟨hd',⟨h₁,h₂,h₃⟩,_⟩ := hd z hz
    exact ⟨hd',h₁.le,h₂.le,interior_subset h₃⟩
  · intro z hz
    exact (point_scalar (hd z hz).2.2.1 ha).symm ▸ (hd z hz).2.2.2
  · let v (y : P) := b⁻¹ • (chart i y - chart i x)
    have hc' : ContinuousAt v x := continuousAt_const.smul (((chart i).continuousAt hi).sub_const _)
    have hv' : ‖v x‖ < 1/2 := by simp [v]
    filter_upwards [hc'.norm.tendsto.eventually_lt_const hv',(chart i).open_source.mem_nhds hi]
      with y hy hy'
    refine ⟨v y,hy.le,?_⟩
    have hvy : chart i x + b • v y = chart i y := by
      rw [show v y = b⁻¹ • (chart i y - chart i x) from rfl,
        smul_inv_smul₀ hb,add_sub_cancel]
    rw [point_scalar (show u (b • v y) ≠ 0 from rep_ne _ _) ha,point_eq (rep_ne _ _)]
    change (chart i).symm (chart i x + b • v y) = y
    rw [hvy,(chart i).left_inv hy']

private theorem small_shift {v : Vec} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (point v), ∃ d : Vec, ‖d‖ ≤ ε ∧ point (v+d) = y := by
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have hm : (point v).val i i ≠ 0 := by rw [point_eq hv]; exact proj_diag_ne.mpr hi
  let s (y : P) := v i • lift i y - v
  have hc : ContinuousAt s (point v) :=
    (continuousAt_const.smul (continuousAt_lift hm)).sub_const _
  have h₀ : s (point v) = 0 := by
    apply sub_eq_zero.mpr
    funext j
    rw [Pi.smul_apply,smul_eq_mul,point_eq hv,lift_mk,mul_div_cancel₀ _ hi]
  filter_upwards [hc.norm.tendsto.eventually_lt_const (by rwa [h₀,norm_zero] :
    ‖s (point v)‖ < ε),(continuous_entry i i).continuousAt.eventually_ne hm] with y hy hy'
  refine ⟨s y,hy.le,?_⟩
  rw [show v + s y = v i • lift i y from add_sub_cancel _ _,
    point_scalar (lift_ne hy') hi,point_eq (lift_ne hy'),mk_lift hy']

private theorem uniform_shift {A : Set ℂ} (ha : IsCompact A) {u : ℂ → Vec}
    (hu : ∀ z ∈ A, ContinuousAt u z) {W : Set Vec} (hw : IsOpen W) (hm : MapsTo u A W) :
    ∃ ε > 0, ∀ z ∈ A, ∀ d : Vec, ‖d‖ ≤ ε → u z + d ∈ W := by
  apply Nine.compact_tube (P := fun p : ℂ × Vec => u p.1 + p.2 ∈ W) ha
  intro z hz
  have hc : ContinuousAt (fun p : ℂ × Vec => u p.1 + p.2) (z,0) :=
    ((hu z hz).comp (f := Prod.fst) continuousAt_fst).add continuousAt_snd
  exact hc.preimage_mem_nhds (hw.mem_nhds (by simpa using hm hz))

private theorem perturb {u : ℂ → Vec}
    (hu : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ u z ∧ u z ∈ room V)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → point (u z) ∈ interior C) :
    ∃ B : Set P, IsCompact B ∧ B ⊆ interior C ∧
      ∀ᶠ y in 𝓝 (point (u 0)), ∃ v : ℂ → Vec, Nice V v ∧ point (v 0) = y ∧
        ∀ z : ℂ, ‖z‖ = 1 → point (v z) ∈ B := by
  have hd (z) (hz : z ∈ closedBall (0:ℂ) 1) := hu z (mem_closedBall_zero_iff.mp hz)
  have hn (z) (hz : z ∈ closedBall (0:ℂ) 1) : u z ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) (hd z hz).2.1)
  have hs := isCompact_sphere (0:ℂ) 1
  have hc : ContinuousOn (point ∘ u) (sphere 0 1) := by
    intro z hz
    have hm := sphere_subset_closedBall hz
    exact ((continuousAt_point (hn z hm)).comp (hd z hm).1.continuousAt).continuousWithinAt
  obtain ⟨B,hB,hsB,hBC⟩ := exists_compact_between (hs.image_of_continuousOn hc) isOpen_interior
    (image_subset_iff.mpr fun z hz => hC z (mem_sphere_zero_iff_norm.mp hz))
  obtain ⟨r,hr,hU⟩ := uniform_shift (isCompact_closedBall (0:ℂ) 1)
    (fun z hz => (hd z hz).1.continuousAt) (room_open V) (fun z hz => (hd z hz).2)
  obtain ⟨s,hs',hW⟩ := uniform_shift hs
    (fun z hz => (hd z (sphere_subset_closedBall hz)).1.continuousAt) (room_open B)
    (fun z hz => ⟨(hd z (sphere_subset_closedBall hz)).2.1,
      (hd z (sphere_subset_closedBall hz)).2.2.1,hsB ⟨z,hz,rfl⟩⟩)
  refine ⟨B,hB,hBC,?_⟩
  filter_upwards [small_shift (hn 0 (mem_closedBall_self zero_le_one)) (lt_min hr hs')]
    with y ⟨d,hd',hy⟩
  obtain ⟨hrd,hsd⟩ := le_min_iff.mp hd'
  refine ⟨fun z => u z + d,?_,hy,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hU z (mem_closedBall_zero_iff.mpr hz) d hrd
    exact ⟨(hu z hz).1.add_const _,h₁.le,h₂.le,interior_subset h₃⟩
  · intro z hz
    exact interior_subset (hW z (mem_sphere_zero_iff_norm.mpr hz) d hsd).2.2

theorem disk_at (hp : Pushed C) (hx : x ∈ C) (hv : V ∈ 𝓝 x) :
    ∃ B : Set P, IsCompact B ∧ B ⊆ interior C ∧
      ∀ᶠ y in 𝓝 x, ∃ v : ℂ → Vec, Nice V v ∧ point (v 0) = y ∧
        ∀ z : ℂ, ‖z‖ = 1 → point (v z) ∈ B := by
  obtain ⟨w,hw,he,ha,hg⟩ := hp x hx
  obtain ⟨a,b,h₁,h₂,H⟩ := shrink ha hw (he.symm ▸ hv) (eventually_nhdsWithin_iff.mp hg)
  let u (z : ℂ) := a • w (b • z)
  have h₀ : point (u 0) = x := by simp only [u,smul_zero,point_scalar hw h₁,he]
  have hc : ∀ z : ℂ, ‖z‖ = 1 → point (u z) ∈ interior C := by
    intro z hz
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    obtain ⟨_,_,hn',h⟩ := H z hz.le
    rw [show u z = _ from rfl,point_scalar hn' h₁]
    exact h (smul_ne_zero h₂ hn)
  have hm := perturb (u := u) (V := V) (fun z hz => ⟨(H z hz).1,(H z hz).2.1⟩) hc
  rwa [h₀] at hm

end Levi.CP2.Ten
