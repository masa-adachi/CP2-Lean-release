import Levi.PencilChamber
import Levi.PencilParametric

/-!
# Joint continuity of the spatial derivative

A jointly continuous family of smooth planar solutions with jointly
continuous right hand side has jointly continuous spatial derivative.
The argument uses interior estimates only, so the domains of the
nearby fibers can vary. In particular the two real scalar moving limits
already imply joint C¹ regularity for the reduced metric.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Set Filter Topology Levi.Transverse MovingLimits PlanarCompact Levi.CP2
open scoped ContDiff

namespace Spatial

variable {U V : ℂ → ℂ → ℝ} {W : Set (ℂ × ℂ)} {z w : ℂ}

structure Graph (U V : ℂ → ℂ → ℝ) (W : Set (ℂ × ℂ)) : Prop where
  opened : IsOpen W
  smooth : ∀ x ∈ W, ContDiffAt ℝ ∞ (U x.1) x.2
  equation : ∀ x ∈ W, planarLap (U x.1) x.2 = V x.1 x.2
  value : ContinuousOn (Function.uncurry U) W
  rhs : ContinuousOn (Function.uncurry V) W

theorem rectangle (ho : IsOpen W) (hx : (z,w) ∈ W) :
    ∃ A D : Set ℂ, IsOpen A ∧ IsOpen D ∧ z ∈ A ∧ w ∈ D ∧ A ×ˢ D ⊆ W := by
  obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hx)
  exact ⟨interior a,interior b,isOpen_interior,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr ha,mem_interior_iff_mem_nhds.mpr hb,
    (Set.prod_mono interior_subset interior_subset).trans hab⟩

theorem Graph.continuous (H : Graph U V W) : ContinuousOn (spatial U) W := by
  rintro ⟨z,w⟩ hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨A,D,ha,hd,hz,hw,hs⟩ := rectangle H.opened hx
  apply tendsto_of_subseq_tendsto
  intro p hp
  have he : ∀ᶠ n in atTop, (p n).1 ∈ A := hp.fst_nhds.eventually (ha.mem_nhds hz)
  have hjoint (y : ℂ) : Tendsto (fun q : ℕ × ℂ => ((p q.1).1,q.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (z,y)) :=
    (hp.fst_nhds.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hsm (y : ℂ) (hy : y ∈ D) := H.smooth (z,y) (hs ⟨hz,hy⟩)
  have hu : Joint D (fun n => U (p n).1) (U z) :=
    ⟨fun y hy => (hsm y hy).continuousAt.continuousWithinAt,fun y hy =>
      (H.value.continuousAt (H.opened.mem_nhds (hs ⟨hz,hy⟩))).tendsto.comp (hjoint y)⟩
  have hl : Joint D (fun n => planarLap (U (p n).1)) (planarLap (U z)) := by
    have hV : ContinuousOn (V z) D := by
      intro y hy
      exact ((H.rhs.continuousAt (H.opened.mem_nhds (hs ⟨hz,hy⟩))).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    refine ⟨hV.congr (fun y hy => H.equation (z,y) (hs ⟨hz,hy⟩)),?_⟩
    intro y hy
    rw [H.equation (z,y) (hs ⟨hz,hy⟩)]
    refine ((H.rhs.continuousAt (H.opened.mem_nhds (hs ⟨hz,hy⟩))).tendsto.comp
      (hjoint y)).congr' ?_
    filter_upwards [tendsto_fst.eventually he,
      tendsto_snd.eventually (hd.mem_nhds hy)] with q hq hy'
    exact (H.equation ((p q.1).1,q.2) (hs ⟨hq,hy'⟩)).symm
  refine ⟨id,moving_gradient hd hsm hu hl ?_ w hw hp.snd_nhds⟩
  intro K _ hK
  filter_upwards [he] with n hn y hy
  exact H.smooth ((p n).1,y) (hs ⟨hn,hK hy⟩)

end Spatial

theorem omittedPoint_joint (a : ℂ) : Continuous (fun p : ℂ × ℂ => omittedPoint p.1 a p.2) := by
  have hv : Continuous (fun p : ℂ × ℂ => (![p.1,1,a] : Vec)) := by
    refine continuous_pi fun i => ?_
    match i with
    | 0 => exact continuous_fst
    | 1 => exact continuous_const
    | 2 => exact continuous_const
  have hc : Continuous (fun p : ℂ × ℂ => omittedLift p.1 a p.2) :=
    (continuous_snd.smul hv).add continuous_const
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hn : omittedLift p.1 a p.2 ≠ 0 := by
    by_cases hs : p.2 = 0
    · exact nonzero_of_coord (i := 2) (by simp [omittedLift,hs])
    · exact nonzero_of_coord (i := 1) (by simp [omittedLift,hs])
  exact (continuousAt_point hn).comp (x := p) hc.continuousAt

namespace SolvedPencil
variable {d : ℕ} {F : Form d} {M : Set P} {t s : ℂ}
variable (S : SolvedPencil F M) (a : ℂ)

theorem regular_chart (a : ℂ) (hM : IsClosed M) (ht : t ∉ badParameters F M)
    (hm : omittedPoint t a s ∉ M) (hk : IsClosed (badParameters F M)) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (t,s), x.1 ∉ badParameters F M ∧ omittedPoint x.1 a x.2 ∉ M :=
  ((show ContinuousAt (@Prod.fst ℂ ℂ) (t,s) from continuousAt_fst).eventually (hk.isOpen_compl.mem_nhds ht)).and
    (((omittedPoint_joint a).continuousAt (x := (t,s))).eventually (hM.isOpen_compl.mem_nhds hm))

theorem continuous_spatial (hM : IsClosed M) (ht : t ∉ badParameters F M)
    (hm : omittedPoint t a s ∉ M) (hk : IsClosed (badParameters F M))
    (h : ∀ᶠ x in 𝓝 (t,s), ContinuousAt (S.localU a) x) :
    ContinuousAt (spatial (Function.curry (S.localU a))) (t,s) := by
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp ((regular_chart a hM ht hm hk).and h)
  have H : Spatial.Graph (Function.curry (S.localU a))
      (fun z w => 4 * ‖omittedP F z a w‖^2 * Real.exp (2 * S.localU a (z,w))) W := by
    have hs (x) (hx : x ∈ W) := S.local_smooth a (hW hx).1.1 (hW hx).1.2
    refine ⟨ho,hs,fun x h => S.local_equation a (hW h).1.1 (hW h).1.2 hM (hs x h),
      fun x h => (hW h).2.continuousWithinAt,?_⟩
    intro x h
    have hc := (omittedFamily_holP F a (S.localU a) x).continuousAt
    exact ((continuousAt_const.mul (hc.norm.pow 2)).mul
      (continuousAt_const.mul (hW h).2).rexp).continuousWithinAt
  exact H.continuous.continuousAt (ho.mem_nhds hx)

theorem local_C1_of_moving (hM : IsClosed M) (ht : t ∉ badParameters F M)
    (hm : omittedPoint t a s ∉ M) (hk : IsClosed (badParameters F M))
    (h : ∀ᶠ x in 𝓝 (t,s), ∀ e ∈ ({1,I} : Set ℂ),
      Nonempty (MovingLimits (Function.curry (S.localU a)) x e)) :
    ContDiffAt ℝ 1 (S.localU a) (t,s) := by
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp ((regular_chart a hM ht hm hk).and h)
  have hx₁ (x) (hy : x ∈ W) := (hW hy).2 1 (by simp)
  have hx₂ (x) (hy : x ∈ W) := (hW hy).2 I (by simp)
  have hs (x) (hy : x ∈ W) :=
    (S.local_smooth a (hW hy).1.1 (hW hy).1.2).differentiableAt (by simp)
  have hc (x) (hy : x ∈ W) : ContinuousAt (S.localU a) x :=
    ((hx₁ x hy).some.frechet (hx₂ x hy).some (hs x hy)).continuousAt
  refine (MovingLimits.joint_C1 ho hx₁ hx₂ hs ?_).contDiffAt (ho.mem_nhds hx)
  intro x hy
  exact (S.continuous_spatial a hM (hW hy).1.1 (hW hy).1.2 hk
    ((ho.eventually_mem hy).mono hc)).continuousWithinAt

end SolvedPencil
end Levi.ConePencil
