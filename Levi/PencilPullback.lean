import Levi.PencilOmission
import Levi.PencilReference

/-!
# Pullback of the solved equation from a bounded chart

The exponent d+2 of the frame includes the vertical Jacobian. In the
reduced equation no division by the polar coefficient is necessary,
including at zeros of any order.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.Transverse Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {F : Form d} {t a w : ℂ}

def omittedP (F : Form d) (t a s : ℂ) := pairing F (omittedLift t a s) ![t,1,a]
def flipCoord (a w : ℂ) := (w - a)⁻¹
def flipUnit (d : ℕ) (a w : ℂ) := (w - a)^(d+2)

theorem omittedP_hol (F : Form d) (t a s : ℂ) : AnalyticAt ℂ (omittedP F t a) s :=
  ((pairing_diff F ![t,1,a]).comp ((differentiable_id.smul_const
    (![t,1,a] : Vec)).add_const ![0,0,1])).analyticAt _

theorem flipCoord_hol (hw : w ≠ a) : AnalyticAt ℂ (flipCoord a) w :=
  (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hw)

theorem flipCoord_deriv (hw : w ≠ a) : deriv (flipCoord a) w = -1 / (w-a)^2 := by
  exact (((hasDerivAt_id' w).sub_const a).inv (sub_ne_zero.mpr hw)).deriv

theorem flipCoord_ne (hw : w ≠ a) : deriv (flipCoord a) w ≠ 0 := by
  rw [flipCoord_deriv hw]
  exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ (sub_ne_zero.mpr hw))

theorem omitted_transition (F : Form d) (t : ℂ) (hw : w ≠ a) :
    F.A ![t,1,w] 2 = flipUnit d a w * omittedP F t a (flipCoord a w) * deriv (flipCoord a) w := by
  have hn := sub_ne_zero.mpr hw
  have h : pairing F ![t,1,w] ![t,1,a] = -(w-a) * F.A ![t,1,w] 2 := by
    have hr := F.radial ![t,1,w]
    simp [pairing,Fin.sum_univ_three] at hr ⊢
    linear_combination hr
  rw [flipCoord_deriv hw,flipUnit,omittedP,flipCoord,omittedLift_eq t hw,pairing_hom,h,
    inv_pow,pow_succ,pow_succ]
  field_simp
  ring

theorem omittedPoint_inverse {s : ℂ} (t a : ℂ) (hs : s ≠ 0) :
    omittedPoint t a s = affinePoint (t,s⁻¹+a) := by
  have hw : s⁻¹+a ≠ a := by simpa using inv_ne_zero hs
  simpa using (omittedPoint_eq t hw)

theorem omittedP_ne {M : Set P} {s : ℂ} (hc : point ![0,0,1] ∉ M)
    (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∈ M) :
    omittedP F t a s ≠ 0 := by
  have hs : s ≠ 0 := fun h => hc (by simpa [omittedPoint,omittedLift,h] using hm)
  rw [omittedPoint_inverse t a hs] at hm
  have hw : s⁻¹+a ≠ a := by simpa using inv_ne_zero hs
  intro he
  apply ht
  right
  refine ⟨(t,s⁻¹+a),⟨hm,?_⟩,rfl⟩
  change F.A ![t,1,s⁻¹+a] 2 = 0
  rw [omitted_transition F t hw]
  simp [flipCoord,he]

/-- Reduced scalar in the original affine frame. -/
def pullSolution (d : ℕ) (a : ℂ) (H : ℂ → ℝ) (w : ℂ) :=
  H (flipCoord a w) - Real.log ‖flipUnit d a w‖

theorem pull_equation {H : ℂ → ℝ} {D : Set ℂ}
    (h : FiberSolution D (omittedP F t a) H) (hw : w ≠ a) (hm : flipCoord a w ∈ D)
    {U : ℂ × ℂ → ℝ} (he : (fun z => U (t,z)) =ᶠ[𝓝 w] pullSolution d a H) :
    FiberEquation (affineFamily F U) t w := by
  have hn : flipUnit d a w ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have hu : AnalyticAt ℂ (flipUnit d a) w := (analyticAt_id.sub analyticAt_const).pow _
  have hl : ContDiffAt ℝ ∞ (fun z => Real.log ‖flipUnit d a z‖) w :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hm' : ContDiffAt ℝ ∞ (H ∘ flipCoord a) w :=
    (h.smooth _ hm).comp w ((flipCoord_hol hw).contDiffAt.restrict_scalars ℝ)
  have hs : ContDiffAt ℝ ∞ (pullSolution d a H) w := hm'.sub hl
  change ContDiffAt ℝ 2 (fun z => U (t,z)) w ∧
    planarLap (fun z => U (t,z)) w = 4 * ‖F.A ![t,1,w] 2‖ ^ 2 * Real.exp (2 * U (t,w))
  refine ⟨(hs.congr_of_eventuallyEq he).of_le (WithTop.coe_le_coe.mpr le_top),?_⟩
  rw [planarLap_congr he,show U (t,w) = _ from he.eq_of_nhds,omitted_transition F t hw]
  change planarLap (fun z => (H ∘ flipCoord a) z - Real.log ‖flipUnit d a z‖) w = _
  rw [planarLap_sub hm' hl,planarLap_log_norm hu hn,sub_zero,
    ConeMetric.lap_comp ((h.smooth _ hm).of_le (WithTop.coe_le_coe.mpr le_top)) (flipCoord_hol hw),
    h.equation _ hm, norm_mul,norm_mul,pullSolution, mul_sub,Real.exp_sub,
    two_mul (Real.log _),Real.exp_add,Real.exp_log (norm_pos_iff.mpr hn)]
  have hn' := norm_ne_zero_iff.mpr hn
  field_simp
  ring

end Levi.ConePencil
