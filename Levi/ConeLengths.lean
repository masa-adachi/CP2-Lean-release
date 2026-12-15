import Levi.ConeCharts
import Levi.ConeFrames

/-!
# Lengths of the projective covector and the transverse derivative

The differential of a transverse coordinate never vanishes in its box.
Under holomorphic reparametrization its squared norm transforms by the
squared modulus of the derivative. This gives the logarithmic transition
formula for the local frame.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.FlowBox

variable {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I} {i j : I} {x : P}

theorem transSq_of_frame {t : P → ℂ} {v : Vec} {a : ℂ}
    (h : ∀ k, deriv (line t v k) 0 = a * F.A v k) :
    transSq t v = weight v * (‖a‖ ^ 2 * weight (F.A v)) := by
  simp only [transSq,h,norm_mul,mul_pow,weight,Finset.mul_sum]

private theorem lift_regular (h : Presents F B) (hi : x ∈ (B.e i).source) :
    F.A (liftP x) ≠ 0 := by
  apply (h.regular _ (liftP_ne x)).mp
  rw [← point_eq (liftP_ne x),point_liftP]
  exact ⟨i,hi⟩

theorem trans_pos (h : Presents F B) (hi : x ∈ (B.e i).source) : 0 < trans (B.t i) x := by
  obtain ⟨a,ha,hd⟩ := frame_point h (liftP_ne x) (i := i) (by rwa [point_liftP])
  rw [trans,transSq_of_frame hd]
  exact mul_pos (weight_pos (liftP_ne x))
    (mul_pos (pow_pos (norm_pos_iff.mpr ha) 2) (weight_pos (lift_regular h hi)))

theorem mass_pos (h : Presents F B) (hi : x ∈ (B.e i).source) : 0 < mass F x :=
  div_pos (weight_pos (lift_regular h hi)) (pow_pos (weight_pos (liftP_ne x)) _)

theorem length_eq (h : Presents F B) (hi : x ∈ (B.e i).source) :
    mass F x = trans (B.t i) x * Real.exp (2 * logFrame F (B.t i) x) := by
  have hp := trans_pos h hi
  rw [logFrame,show ∀ a : ℝ, 2 * (a / 2) = a by intro a; ring,
    Real.exp_sub,Real.exp_log (mass_pos h hi),Real.exp_log hp]
  field_simp

theorem trans_change (h : Presents F B) (hi : x ∈ (B.e i).source)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g (B.t i x))
    (he : ∀ᶠ y in 𝓝 x, B.t j y = g (B.t i y)) :
    trans (B.t j) x = ‖deriv g (B.t i x)‖ ^ 2 * trans (B.t i) x := by
  have ha := analytic_t h (liftP_ne x) (i := i) (by rwa [point_liftP])
  have hline (k : Fin 3) : deriv (line (B.t j) (liftP x) k) 0 =
      deriv g (B.t i x) * deriv (line (B.t i) (liftP x) k) 0 := by
    have hd : AnalyticAt ℂ (line (B.t i) (liftP x) k) 0 :=
      AnalyticAt.comp (g := B.t i ∘ point) (f := axis (liftP x) k)
        (by simpa using ha) (axis_analytic _ _ _)
    have ht : Tendsto (axis (liftP x) k) (𝓝 0) (𝓝 (liftP x)) := by
      simpa using (axis_analytic (liftP x) k 0).continuousAt.tendsto
    have ht' := (continuousAt_point (liftP_ne x)).tendsto.comp ht
    rw [point_liftP] at ht'
    have he' : line (B.t j) (liftP x) k =ᶠ[𝓝 0] g ∘ line (B.t i) (liftP x) k :=
      ht'.eventually he
    have hg' : AnalyticAt ℂ g (line (B.t i) (liftP x) k 0) := by simpa
    rw [he'.deriv_eq,deriv_comp _ hg'.differentiableAt hd.differentiableAt,
      line_zero,point_liftP]
  unfold trans transSq
  simp only [hline,norm_mul,mul_pow,← Finset.mul_sum]
  ring

theorem frame_change (h : Presents F B) (hi : x ∈ (B.e i).source)
    (hj : x ∈ (B.e j).source) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g (B.t i x))
    (he : ∀ᶠ y in 𝓝 x, B.t j y = g (B.t i y)) :
    logFrame F (B.t i) x = logFrame F (B.t j) x + Real.log ‖deriv g (B.t i x)‖ := by
  have ht := trans_change h hi g hg he
  have hn := left_ne_zero_of_mul (ht ▸ (trans_pos h hj).ne' :
    ‖deriv g (B.t i x)‖ ^ 2 * trans (B.t i) x ≠ 0)
  rw [logFrame,logFrame,ht,Real.log_mul hn (trans_pos h hi).ne',Real.log_pow]
  norm_num
  ring

end Levi.CP2.ConeMetric
