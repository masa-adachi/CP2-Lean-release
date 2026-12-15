import Levi.PenaltySequence
import Levi.EuclideanGraph

/-!
# The approximate equation on the punctured cone

At each interior point the residual tends to zero jointly in the
sequence index and the spatial variable. The estimates here are local
and do not depend on a lower bound for the distance to the deleted set
on the whole domain.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.FlowBox
open scoped ContDiff Manifold
variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K} {v : Vec}

def coneOpen (K : Set P) := {v : Vec | v ≠ 0 ∧ point v ∈ Kᶜ}

theorem cone_isOpen (hc : IsClosed K) : IsOpen (coneOpen K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  exact inter_mem (isOpen_ne.mem_nhds hv.1)
    ((continuousAt_point hv.1).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hv.2))

theorem cone_lap {f : P → ℝ} (hv : v ≠ 0) (hf : SmoothScalarAt f (point v)) :
    weight v * flatLap (f ∘ point) v = lap f (point v) :=
  (lapAt_eq _ hv ((smooth_lift hv hf).of_le (by exact WithTop.coe_le_coe.mpr le_top))).symm

def source (S : Initial B K) (v : Vec) (t : ℝ) :=
  (S.E (point v) * Real.exp (2*t) - S.Q (point v)) / weight v

theorem source_cont (S : Initial B K) (hc : IsClosed K) (hv : v ∈ coneOpen K) (t : ℝ) :
    ContinuousAt (fun p : Vec × ℝ => source S p.1 p.2) (v,t) := by
  have he := S.continuous.continuousAt (hc.isOpen_compl.mem_nhds hv.2)
  have hq := (S.smooth _ hv.2).continuousAt
  have hp : ContinuousAt (fun p : Vec × ℝ => point p.1) (v,t) :=
    (continuousAt_point (v := (v,t).1) hv.1).comp (x := (v,t)) continuousAt_fst
  exact (((he.comp (x := (v,t)) (f := fun p : Vec × ℝ => point p.1) hp).mul (continuousAt_const.mul continuousAt_snd).rexp).sub
    (hq.comp (x := (v,t)) (f := fun p : Vec × ℝ => point p.1) hp)).div ((weight_smooth v).continuousAt.comp (x := (v,t)) (f := Prod.fst) continuousAt_fst)
      (weight_pos hv.1).ne'

variable (A : ApproxFamily S)
def ApproxFamily.lifted (A : ApproxFamily S) (n : ℕ) := A.u n ∘ point

theorem ApproxFamily.residual (hv : v ∈ coneOpen K) :
    Tendsto (fun p : ℕ × Vec => flatLap (A.lifted p.1) p.2 -
      source S p.2 (A.lifted p.1 p.2)) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
  obtain ⟨U,hU,hl⟩ := A.local_eq _ hv.2
  have ht : Tendsto (fun p : ℕ × Vec => A.rate p.1 / weight p.2)
      (atTop ×ˢ 𝓝 v) (𝓝 0) := by
    simpa only [zero_div] using (A.rate_zero.comp (tendsto_fst (g := 𝓝 v))).div
      ((weight_smooth v).continuousAt.tendsto.comp tendsto_snd) (weight_pos hv.1).ne'
  apply squeeze_zero_norm' _ ht
  have hn : ∀ᶠ z : Vec in 𝓝 v, z ≠ 0 := isOpen_ne.mem_nhds hv.1
  have hm : ∀ᶠ z : Vec in 𝓝 v, point z ∈ U := (continuousAt_point hv.1).preimage_mem_nhds hU
  filter_upwards [tendsto_fst.eventually hl,tendsto_snd.eventually hn,
    tendsto_snd.eventually hm] with p hp hz hu
  have hw := weight_pos hz
  rw [Real.norm_eq_abs,source,← mul_div_cancel_left₀
    (flatLap (A.lifted p.1) p.2) hw.ne',← sub_div,abs_div,abs_of_pos hw]
  apply div_le_div_of_nonneg_right _ hw.le
  rw [lifted,cone_lap hz (A.smooth _ _),Function.comp_apply]
  convert (hp (point p.2) hu).2 using 2
  ring

theorem ApproxFamily.lap_bound (hc : IsClosed K) (hv : v ∈ coneOpen K) :
    ∃ M : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 v, |flatLap (A.lifted p.1) p.2| ≤ M := by
  have ha := S.continuous.continuousAt (hc.isOpen_compl.mem_nhds hv.2)
  have hb := (S.smooth _ hv.2).continuousAt
  let b (z : Vec) := (|S.E (point z)| * Real.exp (2 * A.C) + |S.Q (point z)|) / weight z
  have hu : ContinuousAt b v :=
    (((ha.comp (continuousAt_point hv.1)).abs.mul continuousAt_const).add
      (hb.comp (continuousAt_point hv.1)).abs).div (weight_smooth v).continuousAt (weight_pos hv.1).ne'
  refine ⟨1 + (b v + 1),?_⟩
  have hn : ∀ᶠ z : Vec in 𝓝 v, z ≠ 0 := isOpen_ne.mem_nhds hv.1
  filter_upwards [(A.residual hv).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)),
    tendsto_snd.eventually hn,tendsto_snd.eventually (hu.eventually
      (gt_mem_nhds (show b v < b v + 1 by linarith)))] with p h hz h'
  have he : |source S p.2 (A.lifted p.1 p.2)| ≤ b p.2 := by
    rw [source,abs_div,abs_of_pos (weight_pos hz)]
    apply div_le_div_of_nonneg_right _ (weight_pos hz).le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mp (A.bounded _ _)).2 (by norm_num))) (abs_nonneg _)) le_rfl
  have htri (a b : ℝ) : |a| ≤ |a - b| + |b| := by simpa using (abs_add_le (a-b) b)
  exact (htri _ _).trans (add_le_add (le_of_lt h) (he.trans (le_of_lt h')))

end Levi.CP2.ConeMetric
