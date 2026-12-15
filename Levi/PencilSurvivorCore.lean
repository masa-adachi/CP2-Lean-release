import Levi.PencilSurvivorSides
import Levi.PencilSpatialCharts
import Levi.PencilTransport

/-!
# The interior chart of a surviving cut

Place infinity on the opposite side on the limiting fiber and use that
fixed frame on nearby fibers. This works simultaneously on all components
of a given side. Even when the limiting boundary is singular, only the
inclusion of the frontier in the real cut is needed.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.Transverse Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {z c a x : ℂ}

theorem AtCenter.isolated_omitted (h : AtCenter F) (t a x : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, omittedP F t a y ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    exact ((omittedP_hol F t a 0).continuousAt.eventually_ne
      (h.omittedP_zero_ne t a)).filter_mono nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℂ => y⁻¹+a) (𝓝[≠] x) (𝓝[≠] (x⁻¹+a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuousAt_id.inv₀ hx).add_const a).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he => hy (inv_injective (add_right_cancel he))
  filter_upwards [(continuousAt_id.eventually_ne hx).filter_mono nhdsWithin_le_nhds,
    ht.eventually (h.isolated_affine t (x⁻¹+a))] with y hy hn
  exact fun he => hn ((omittedP_zero_iff F t a hy).mp he)

namespace SolvedPencil
variable {S : SolvedPencil F M} {h : PencilSides M}

/-- Data at one limiting parameter. No regularity of its cut is imposed. -/
structure FiberControl (S : SolvedPencil F M) (h : PencilSides M) (z : ℂ) : Prop where
  center : AtCenter F
  avoids : point ![0,0,1] ∉ M
  closed : IsClosed M
  both : ∀ i, ∃ a : ℂ, affinePoint (z,a) ∈ h.side i
  lower : ∀ i a, affinePoint (z,a) ∈ h.side (!i) → ∀ x, omittedPoint z a x ∈ h.side i →
    ∃ m : ℝ, ∀ᶠ p in (𝓝[(badParameters F M)ᶜ] z) ×ˢ 𝓝 x, m ≤ S.localU a p
  collar : ∀ c, affinePoint (z,c) ∈ M → ∃ profile err : ℂ → ℝ,
    Tendsto err (𝓝 c) (𝓝 0) ∧ ∀ᶠ x in 𝓝 c, affinePoint (z,x) ∉ M →
      ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z, |S.U (t,x) - profile x| ≤ err x

namespace FiberControl
variable (B : S.FiberControl h z)

private theorem outside (h : PencilSides M) (i : Bool) {p : P} (hp : p ∈ h.side i) :
    p ∉ M := by
  change p ∈ Mᶜ
  rw [← h.cover_other i]
  exact Or.inl hp

private theorem chart_cont (z a : ℂ) : Continuous (omittedPoint z a) :=
  (omittedPoint_joint a).comp (continuous_const.prodMk continuous_id)

include B in
private theorem collar_change (i : Bool) (a : ℂ)
    (hx : x ∈ frontier (omittedPoint z a ⁻¹' h.side i)) :
    ∃ profile err : ℂ → ℝ, Tendsto err (𝓝[omittedPoint z a ⁻¹' h.side i] x) (𝓝 0) ∧
      ∀ᶠ y in 𝓝[omittedPoint z a ⁻¹' h.side i] x, ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z,
        |S.localU a (t,y) - profile y| ≤ err y := by
  have hm := (chart_cont z a).frontier_preimage_subset (h.side i) hx
  rw [h.boundary,mem_preimage] at hm
  have hn : x ≠ 0 := by
    rintro rfl
    exact B.avoids (by simpa [omittedPoint,omittedLift] using hm)
  rw [omittedPoint_inverse z a hn] at hm
  obtain ⟨u,e,he,hb⟩ := B.collar _ hm
  have hi : ContinuousAt (fun y : ℂ => y⁻¹+a) x := (continuousAt_id.inv₀ hn).add_const a
  refine ⟨fun y => u (y⁻¹+a) + Real.log ‖flipUnit d a (y⁻¹+a)‖, fun y => e (y⁻¹+a),
    (he.comp hi.tendsto).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuousAt_id.eventually_ne hn).and (hi.eventually hb))] with y hy hy'
  have hmy := outside h i (show omittedPoint z a y ∈ h.side i from hy)
  have hn' : y ≠ 0 := hy'.1
  rw [omittedPoint_inverse z a hn'] at hmy
  filter_upwards [hy'.2 hmy] with t ht
  simpa [localU,hn'] using ht

include B in
private theorem regular (i : Bool) (a : ℂ) (K : Set ℂ) (hk : IsCompact K)
    (hs : K ⊆ omittedPoint z a ⁻¹' h.side i) :
    ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z, ∀ w ∈ K,
      ContDiffAt ℝ ∞ (fun x => S.localU a (t,x)) w ∧
      planarLap (fun x => S.localU a (t,x)) w =
        4 * ‖omittedP F t a w‖^2 * Real.exp (2 * S.localU a (t,w)) := by
  have ht : ∀ᶠ t in 𝓝 z, ∀ x ∈ K, omittedPoint t a x ∉ M :=
    hk.eventually_forall_of_forall_eventually fun x hx =>
      ((omittedPoint_joint a).continuousAt (x := (z,x))).preimage_mem_nhds
        (B.closed.isOpen_compl.mem_nhds (outside h i (hs hx)))
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht ho w hw
  have hsm := S.local_smooth a ht (ho w hw)
  exact ⟨hsm,S.local_equation a ht (ho w hw) B.closed hsm⟩

include B in
private theorem of_frame {G : MetricFamily} {W : ℂ × ℂ → ℂ} {b : ℂ × ℂ → ℝ}
    (i : Bool) (ha : affinePoint (z,a) ∈ h.side (!i))
    (hw : ContDiffAt ℝ 1 W (z,c)) (hb : ContDiffAt ℝ 1 b (z,c))
    (hi : omittedPoint z a (W (z,c)) ∈ h.side i)
    (he : ∀ᶠ p in 𝓝 (z,c), G.U p = S.localU a (p.1,W p) + b p) :
    Nonempty (InteriorChart G (badParameters F M) z c) := by
  let D := omittedPoint z a ⁻¹' h.side i
  have hj (x : ℂ) : ContinuousAt (fun p : ℂ × ℂ => omittedP F p.1 a p.2) (z,x) :=
    (omittedFamily_holP F a (S.localU a) (z,x)).continuousAt
  have hprod (y : ℂ) : ((𝓝[(badParameters F M)ᶜ] z) ×ˢ 𝓝 y) ≤ 𝓝 (z,y) := by
    rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl
  let A : Surviving (𝓝[(badParameters F M)ᶜ] z) :=
    { D := D
      openD := (h.opened i).preimage (chart_cont z a)
      bounded := h.bounded i ha
      P := omittedP F z a
      Pn := fun t => omittedP F t a
      U := fun t w => S.localU a (t,w)
      coefficients := fun w _ => ((hj w).tendsto.comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
      equations := fun w hw => (B.regular i a {w} isCompact_singleton
        (singleton_subset_iff.mpr hw)).mono fun _ ht => (ht w rfl).2
      collar := fun _ => B.collar_change i a }
  have hA : A.ChartControl :=
    ⟨fun w _ => B.center.isolated_omitted z a w,fun w _ => (hj w).tendsto.mono_left (hprod w),
     B.regular i a⟩
  exact ⟨⟨A,hA,fun w _ => (omittedP_hol F z a w).contDiffAt.restrict_scalars ℝ,
    B.lower i a ha,W,b,hw,hb,hi,he.filter_mono (hprod c)⟩⟩


private theorem choose_side (h : PencilSides M) {p : P} (hp : p ∉ M) :
    ∃ i, p ∈ h.side i := by
  change p ∈ Mᶜ at hp
  rw [← h.cover] at hp
  exact hp.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

include B in
/-- Interior chart in the original affine frame. -/
theorem affine (hm : affinePoint (z,c) ∉ M) :
    Nonempty (InteriorChart (affineFamily F S.U) (badParameters F M) z c) := by
  obtain ⟨i,hi⟩ := choose_side h hm
  obtain ⟨a,ha⟩ := B.both (!i)
  have hn : c ≠ a := by
    rintro rfl
    exact disjoint_left.mp (h.disjoint_other i) hi ha
  have hu : AnalyticAt ℂ (fun p : ℂ × ℂ => flipUnit d a p.2) (z,c) :=
    (analyticAt_snd.sub analyticAt_const).pow _
  have hn' : flipUnit d a c ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hn)
  have hl : ContDiffAt ℝ 1 (fun p : ℂ × ℂ => Real.log ‖flipUnit d a p.2‖) (z,c) :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn').log (norm_ne_zero_iff.mpr hn')
  have hw : AnalyticAt ℂ (fun p : ℂ × ℂ => flipCoord a p.2) (z,c) :=
    (analyticAt_snd.sub analyticAt_const).inv (sub_ne_zero.mpr hn)
  refine B.of_frame i ha (hw.contDiffAt.restrict_scalars ℝ) hl.neg ?_ ?_
  · exact (omittedPoint_eq z hn).symm ▸ hi
  · filter_upwards [continuousAt_snd.eventually_ne hn] with p hp
    have he := (S.localU_pull (t := p.1) a hp).eq_of_nhds
    exact he.trans (sub_eq_add_neg _ _)

private theorem factor (a b : ℂ) (hx : x ≠ 0) :
    x⁻¹ + a - b = (1+(a-b)*x)*x⁻¹ := by field_simp; ring

include B in
/-- The omitted chart may be chosen independently of the two sides,
including when the interior point is the center of the pencil. -/
theorem omitted (a : ℂ) (hm : omittedPoint z a c ∉ M) :
    Nonempty (InteriorChart (omittedFamily F a (S.localU a)) (badParameters F M) z c) := by
  obtain ⟨i,hi⟩ := choose_side h hm
  obtain ⟨b,hb⟩ := B.both (!i)
  let U (p : ℂ × ℂ) := 1+(a-b)*p.2
  have hh : U (z,c) ≠ 0 ∧ omittedPoint z b (c / U (z,c)) ∈ h.side i := by
    by_cases hc : c = 0
    · simpa [U,hc,omittedPoint,omittedLift] using hi
    rw [omittedPoint_inverse z a hc] at hi
    have hn : c⁻¹ + a ≠ b := by
      intro he
      exact disjoint_left.mp (h.disjoint_other i) (he ▸ hi) hb
    have hc' := sub_ne_zero.mpr hn
    rw [factor a b hc] at hc'
    refine ⟨left_ne_zero_of_mul hc',?_⟩
    have he : flipCoord b (c⁻¹+a) = c / U (z,c) := by
      rw [flipCoord,factor a b hc,mul_inv_rev,inv_inv,div_eq_mul_inv]
    rw [← he]
    exact (omittedPoint_eq z hn).symm ▸ hi
  have hu : AnalyticAt ℂ U (z,c) := analyticAt_const.add (analyticAt_const.mul analyticAt_snd)
  have hw : AnalyticAt ℂ (fun p => p.2 / U p) (z,c) := analyticAt_snd.div hu hh.1
  have hl : ContDiffAt ℝ 1 (fun p => Real.log ‖U p^(d+2)‖) (z,c) :=
    (((hu.pow (d+2)).contDiffAt.restrict_scalars ℝ).norm ℂ (pow_ne_zero _ hh.1)).log
      (norm_ne_zero_iff.mpr (pow_ne_zero _ hh.1))
  refine B.of_frame i hb (hw.contDiffAt.restrict_scalars ℝ) hl.neg hh.2 ?_
  filter_upwards [hu.continuousAt.eventually_ne hh.1] with p hp
  exact (S.local_change_fixed a b (s := p.2) hp p.1).trans (sub_eq_add_neg _ _)

end FiberControl

theorem _root_.Levi.ConePencil.InteriorChart.continuousAt
    {G : MetricFamily} {K : Set ℂ} (A : InteriorChart G K z c) (hk : Kᶜ ∈ 𝓝 z) :
    ContinuousAt (fun p : ℂ × ℂ =>
      (G.U p,fiberGradient (fun y => G.U (p.1,y)) p.2)) (z,c) := by
  have he := nhdsWithin_eq_nhds.mpr hk
  haveI : NeBot (𝓝[Kᶜ] z) := by rw [he]; infer_instance
  obtain ⟨a,b,ht⟩ := A.limit
  rw [he,← nhds_prod_eq] at ht
  have h := tendsto_nhds_unique (ht.mono_left (pure_le_nhds _)) (tendsto_pure_nhds _ _)
  rw [h] at ht
  exact ht

end SolvedPencil
end Levi.ConePencil
