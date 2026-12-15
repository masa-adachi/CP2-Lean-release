import Levi.ConeLengths
import Levi.ConePotential
import Levi.ConeSmooth
import Levi.ConeScaling

/-!
# The background of O(d+2) in a foliation chart

Writing dt = a A on the cone, the logarithmic norm of the frame of A
relative to dt is −(d+2) log(weight)/2 − log|a|. The second summand is
pluriharmonic. This gives the constant trace with the sign of the paper.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {i : I} {x : P} {v : Vec}

def twist (d : ℕ) : ℝ := (d : ℝ) + 2

theorem mass_nonneg (F : Form d) (x : P) : 0 ≤ mass F x :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (pow_pos (weight_pos (liftP_ne x)) _).le

theorem mass_smooth (F : Form d) (x : P) : SmoothScalarAt (mass F) x := by
  apply descend_smooth
  intro v hv _
  apply (massAt_smooth F hv).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw
  exact massAt_eq F hw

theorem mass_cont (F : Form d) : Continuous (mass F) :=
  continuous_iff_continuousAt.mpr fun x => (mass_smooth F x).continuousAt

theorem trans_smooth (h : Presents F B) (hi : x ∈ (B.e i).source) :
    SmoothScalarAt (trans (B.t i)) x := by
  apply descend_smooth
  intro v hv he
  have ht := analytic_t h hv (i := i) (by rwa [he])
  apply (transSq_smooth ht).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
    ht.eventually_analyticAt] with w hw ha
  exact transSq_eq _ hw ha

theorem logFrame_germ (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    ∃ a : Vec → ℂ, AnalyticAt ℂ a v ∧ a v ≠ 0 ∧
      ∀ᶠ w in 𝓝 v, logFrame F (B.t i) (point w) =
        (-(twist d) / 2) * Real.log (weight w) - Real.log ‖a w‖ := by
  have ht := analytic_t h hv hi
  obtain ⟨a,ha,hn,he⟩ := frame_germ h hv hi ht
  have hp : F.A v ≠ 0 := (h.regular v hv).mp ⟨i,by rwa [← point_eq hv]⟩
  have hc : Continuous F.A := continuous_pi (fun j => (F.entire j).continuous)
  refine ⟨a,ha,hn,?_⟩
  filter_upwards [he,ht.eventually_analyticAt,ha.continuousAt.eventually_ne hn,
    continuousAt_id.eventually_ne (show id v ≠ 0 from hv),hc.continuousAt.eventually_ne hp]
    with w hd htw hw hw' hfw
  change w ≠ 0 at hw'
  have h₁ := (weight_pos (show w ≠ 0 from hw')).ne'
  have h₂ := (weight_pos hfw).ne'
  have h₃ := norm_ne_zero_iff.mpr hw
  rw [logFrame,massAt_eq F hw',transSq_eq _ hw' htw,transSq_of_frame hd,massAt,
    Real.log_div h₂ (pow_ne_zero _ h₁),Real.log_mul h₁ (mul_ne_zero (pow_ne_zero _ h₃) h₂),
    Real.log_mul (pow_ne_zero _ h₃) h₂,Real.log_pow,Real.log_pow,twist]
  push_cast
  ring

theorem logFrame_smooth (h : Presents F B) (hi : x ∈ (B.e i).source) :
    SmoothScalarAt (logFrame F (B.t i)) x := by
  apply descend_smooth
  intro v hv he
  obtain ⟨a,ha,hn,hg⟩ := logFrame_germ h hv (i := i) (by rwa [he])
  have hd : ContDiffAt ℝ ∞ (fun w => Real.log ‖a w‖) v :=
    ((ha.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hw := (weight_smooth v).log (weight_pos hv).ne'
  exact (((contDiffAt_const (c := -(twist d) / 2)).mul hw).sub hd).congr_of_eventuallyEq hg

theorem trace_cone (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    lapAt (logFrame F (B.t i)) v = -4 * twist d := by
  obtain ⟨a,ha,hn,hg⟩ := logFrame_germ h hv hi
  have hd (j : Fin 3) : planarLap (line (logFrame F (B.t i)) v j) 0 =
      (-(twist d) / 2) * planarLap (fun z => Real.log (weight (axis v j z))) 0 := by
    have hax := axis_analytic v j 0
    have he : Tendsto (axis v j) (𝓝 0) (𝓝 v) := by simpa using hax.continuousAt.tendsto
    have hc : AnalyticAt ℂ (a ∘ axis v j) 0 :=
      AnalyticAt.comp (f := axis v j) (g := a) (by simpa using ha) hax
    have hw : ContDiffAt ℝ ∞ (fun z => Real.log (weight (axis v j z))) 0 :=
      ((weight_smooth _).comp _ (hax.contDiffAt.restrict_scalars ℝ)).log
        (by simpa using (weight_pos hv).ne')
    have hn' : (a ∘ axis v j) 0 ≠ 0 := by simpa using hn
    have hs : ContDiffAt ℝ ∞ (fun z => Real.log ‖(a ∘ axis v j) z‖) 0 :=
      ((hc.contDiffAt.restrict_scalars ℝ).norm ℂ hn').log (norm_ne_zero_iff.mpr hn')
    rw [planarLap_congr (show line (logFrame F (B.t i)) v j =ᶠ[𝓝 0]
      fun z => (-(twist d) / 2) * Real.log (weight (axis v j z)) -
        Real.log ‖(a ∘ axis v j) z‖ from he.eventually hg),
      planarLap_sub (contDiffAt_const.mul hw) hs,lap_const_mul _ hw,
      planarLap_log_norm hc hn',sub_zero]
  unfold lapAt
  simp_rw [hd]
  rw [← Finset.mul_sum,mul_left_comm,weight_lap hv]
  ring

theorem trace_frame (h : Presents F B) (hi : x ∈ (B.e i).source) :
    lap (logFrame F (B.t i)) x = -4 * twist d :=
  trace_cone h (liftP_ne x) (i := i) (by rwa [point_liftP])

end Levi.CP2.ConeMetric
