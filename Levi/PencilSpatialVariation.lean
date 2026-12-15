import Levi.PencilSpatialCharts
import Levi.PencilMotionVariation
import Levi.PencilHeight

/-!
# The ordinary estimates from scalar limits and collar quotients

At the reference parameter the derivative of the transported density
is the intrinsic variation. The linear height bound on its two real
quotients passes to the derivative on the collar, and the order of the
height converts this into decay in the distance to the cut.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Set Filter Topology Metric Levi.Transverse Levi.CP2
open scoped ContDiff

namespace CollarMotion
variable {G : MetricFamily} {V : Set (ℂ × ℂ)} {z w : ℂ} {D : Set ℂ}
  (A : CollarMotion G V z (frontier D))

def Controlled : Prop :=
  ∃ Y : HeightRegions D, Y.Adapted A.W ∧ ∀ e ∈ ({1,I} : Set ℂ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in paramFilter z, ∀ w ∈ Y.collar,
      |fiberQuot A.logDensity e p w| ≤ C * Y.y w

theorem logDensity_base (hw : w ∈ A.W) (hp : AnalyticAt ℂ G.P (z,w))
    (hu : ContDiffAt ℝ 1 G.U (z,w)) :
    DifferentiableAt ℝ (fun t => A.logDensity t w) z := by
  have hs : DifferentiableAt ℝ (fun t => A.T (t,w)) z :=
    ((A.hol z (mem_ball_self A.pos) w hw).comp (f := fun t => (t,w))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.restrictScalars ℝ
  have hU : DifferentiableAt ℝ G.U (z,A.T (z,w)) := by
    rw [A.initial w hw]
    exact hu.differentiableAt le_rfl
  have hc := (A.correction_smooth hw hp).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun t => G.U (t,A.T (t,w)) + A.correction (t,w)) z
  have h₁ : DifferentiableAt ℝ (fun t => G.U (t,A.T (t,w))) z :=
    hU.comp (g := G.U) (f := fun t => (t,A.T (t,w))) z (differentiableAt_id.prodMk hs)
  have h₂ : DifferentiableAt ℝ (fun t => A.correction (t,w)) z :=
    hc.comp (g := A.correction) (f := fun t => (t,w)) z
      (differentiableAt_id.prodMk (differentiableAt_const w))
  exact h₁.add h₂

private theorem deriv_bound {e : ℂ} {C : ℝ} {Y : HeightRegions D} (hy : w ∈ Y.collar)
    (hd : DifferentiableAt ℝ (fun t => A.logDensity t w) z)
    (h : ∀ᶠ p in paramFilter z, ∀ u ∈ Y.collar, |fiberQuot A.logDensity e p u| ≤ C * Y.y u) :
    |fderiv ℝ (fun t => A.logDensity t w) z e| ≤ C * Y.y w := by
  have ht : Tendsto (fun r : ℝ => (z,r)) (𝓝[≠] 0) (paramFilter z) :=
    tendsto_const_nhds.prodMk tendsto_id
  apply le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero.abs
  filter_upwards [ht.eventually h] with r hr
  exact hr w hy

open private wir_real from Levi.PencilChamber

theorem variation_order (hc : A.Controlled) (ho : IsOpen D)
    (hp : ∀ w ∈ D, AnalyticAt ℂ G.P (z,w)) (hq : ∀ w ∈ D, AnalyticAt ℂ G.Q (z,w))
    (hu : ∀ w ∈ D, ContDiffAt ℝ 1 G.U (z,w)) (p : ℂ) (hb : p ∈ frontier D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[D] p, ‖G.r z w‖ ≤ C * infDist w Dᶜ := by
  obtain ⟨Y,ha,hq'⟩ := hc
  obtain ⟨C₁,h₁,q₁⟩ := hq' 1 (by simp)
  obtain ⟨C₂,h₂,q₂⟩ := hq' I (by simp)
  obtain ⟨C,hC,q⟩ := ha.order p hb
  have hy : Y.y p < 3 := by
    have hn : p ∉ D := fun h => hb.2 (ho.interior_eq.symm ▸ h)
    exact lt_of_le_of_lt (le_of_not_gt (mt (Y.positive p).mpr hn)) (by norm_num)
  refine ⟨(C₁+C₂)/2*C,by positivity,?_⟩
  filter_upwards [q,self_mem_nhdsWithin,
    (Y.cont.continuousAt.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds]
    with w hw hd hlt
  have hmem : w ∈ Y.collar := ⟨(Y.positive w).mp hd,hlt⟩
  have hm := ha.near w hd hlt.le
  have hf := A.logDensity_base hm (hp w hd) (hu w hd)
  have hb₁ := A.deriv_bound hmem hf q₁
  have hb₂ := A.deriv_bound hmem hf q₂
  rw [← A.variation hm (hp w hd) (hq w hd) (hu w hd),wir_real hf,
    hf.lineDeriv_eq_fderiv,hf.lineDeriv_eq_fderiv,norm_div,Complex.norm_ofNat]
  apply le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add hb₁ hb₂) (by norm_num))
  rw [← add_mul,mul_div_right_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

end CollarMotion

namespace SolvedPencil
variable {d : ℕ} {F : Form d} {M : Set P} {t : ℂ}

/-- The scalar estimates suffice for the three interior regularity
properties and the boundary variation of each of the two solved charts. -/
theorem ordinary_of_limits (S : SolvedPencil F M) (hM : IsClosed M)
    (ht : t ∉ badParameters F M) (hk : IsClosed (badParameters F M)) (h : S.ScalarLimits)
    (hc : ∀ i, let a := (S t ht).domains.a i
      ∃ A : CollarMotion (omittedFamily F a (S.localU a)) (omittedReal M a) t
        (frontier ((S t ht).domains.D i)), A.Controlled) :
    S.OrdinaryEstimates t ht := by
  have hm (i) (s) (hs : s ∈ (S t ht).domains.D i) :
      omittedPoint t ((S t ht).domains.a i) s ∉ M := by
    intro hm
    have hf : s ∈ frontier ((S t ht).domains.D i) := by
      rw [(S t ht).domains.exactBoundary]
      exact hm
    exact hf.2 (((S t ht).domains.opened i).interior_eq.symm ▸ hs)
  have hu (i) (s) (hs : s ∈ (S t ht).domains.D i) :=
    S.local_C1 _ hM ht (hm i s hs) hk h
  have hr (i) (s) (hs : s ∈ (S t ht).domains.D i) :=
    S.regularity _ hM ht (hm i s hs) hk (hu i s hs)
  refine ⟨fun i s hs => (hr i s hs).1,fun i s hs => (hr i s hs).2.1,
    fun i s hs => (hr i s hs).2.2,?_⟩
  intro i
  obtain ⟨A,hA⟩ := hc i
  exact A.variation_order hA ((S t ht).domains.opened i)
    (fun _ _ => omittedFamily_holP _ _ _ _) (fun _ _ => omittedFamily_holQ _ _ _ _) (hu i)

end SolvedPencil
end Levi.ConePencil
