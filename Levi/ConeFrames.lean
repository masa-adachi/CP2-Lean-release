import Levi.ConeMetric
import Levi.NoEquation

/-!
# A holomorphic frame for the transverse derivative on the cone

The differential of a transverse coordinate is proportional to the
defining projective covector. Dividing one nonzero component gives
the same holomorphic multiplier for all coordinate directions.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.FlowBox

variable {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I} {i : I} {v : Vec}

/-- The derivatives in the affine cone coordinates vary holomorphically. -/
theorem line_deriv_analytic {t : P → ℂ} (ha : AnalyticAt ℂ (t ∘ point) v) (j : Fin 3) :
    AnalyticAt ℂ (fun w => deriv (line t w j) 0) v := by
  apply (grad_analytic ha j).congr
  filter_upwards [ha.eventually_analyticAt] with w hw
  exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (axis_deriv w j 0) (by simp)).deriv.symm

theorem frame_point (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ j, deriv (line (B.t i) v j) 0 = a * F.A v j := by
  obtain ⟨a,ha,hd⟩ := h.differential i v hv hi
  refine ⟨a,ha,fun j => ?_⟩
  simpa [line,Pi.single_apply] using
    (hd (axis v j) 0 _ (axis_zero v j) (axis_deriv v j 0)).deriv

theorem frame_germ (h : Presents F B) (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (ha : AnalyticAt ℂ (B.t i ∘ point) v) :
    ∃ a : Vec → ℂ, AnalyticAt ℂ a v ∧ a v ≠ 0 ∧
      ∀ᶠ w in 𝓝 v, ∀ j, deriv (line (B.t i) w j) 0 = a w * F.A w j := by
  have hn : F.A v ≠ 0 := (h.regular v hv).mp ⟨i,by rwa [point_eq hv] at hi⟩
  obtain ⟨k,hk⟩ := nonzero_coord hn
  let a : Vec → ℂ := fun w => deriv (line (B.t i) w k) 0 / F.A w k
  refine ⟨a,(line_deriv_analytic ha k).div (F.analytic k v) hk,?_,?_⟩
  · obtain ⟨c,hc,hd⟩ := frame_point h hv hi
    exact div_ne_zero (by rw [hd]; exact mul_ne_zero hc hk) hk
  · filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
      (continuousAt_point hv).eventually ((B.e i).open_source.eventually_mem hi),
      (F.analytic k v).continuousAt.eventually_ne hk] with w hw hwi hwk j
    obtain ⟨c,_,hd⟩ := frame_point (v := w) h hw hwi
    have he : a w = c := by
      unfold a
      rw [hd,mul_div_cancel_right₀ _ hwk]
    rw [he,hd]

end Levi.CP2.ConeMetric
