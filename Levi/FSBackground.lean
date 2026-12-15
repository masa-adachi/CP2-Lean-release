import Levi.ConeCurvature
import Levi.ConeMixed
import Levi.ConeGradScaling
import Levi.ConeMaximum

/-!
# The Fubini–Study background, with no geometric input beyond a presentation

The operator is local and acts on smooth germs. Passing the second
derivative through a change of representative requires only two finite
derivatives on a neighborhood, even when all orders exist at the center.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {i : I} {x : P} {f g : P → ℝ}

theorem smooth_liftP (hf : SmoothScalarAt f x) :
    ContDiffAt ℝ ∞ (f ∘ point) (liftP x) :=
  smooth_lift (liftP_ne _) (by rwa [point_liftP])

theorem lap_smooth (hf : SmoothScalarAt f x) : SmoothScalarAt (lap f) x := by
  apply descend_smooth
  intro v hv he
  have hd := smooth_lift hv (f := f) (by rwa [he])
  have h₂ : ContDiffAt ℝ 2 (f ∘ point) v := hd.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  apply (lapAt_smooth hd).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
    h₂.eventually (by simp)] with w hw hh
  exact lapAt_eq f hw hh

theorem lap_germ (he : f =ᶠ[𝓝 x] g) : lap f x = lap g x := by
  unfold lap lapAt
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have ht : Tendsto (axis (liftP x) j) (𝓝 0) (𝓝 (liftP x)) := by
    simpa using (axis_analytic (liftP x) j 0).continuousAt.tendsto
  have hp : Tendsto point (𝓝 (liftP x)) (𝓝 x) := by
    simpa using (continuousAt_point (liftP_ne x)).tendsto
  exact planarLap_congr ((hp.comp ht).eventually he)

theorem gradient : GradientIdentity lap grad := by
  intro x f hf
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [grad,Real.sq_sqrt (gradSqAt_nonneg _ _),lap,lapAt_sq (smooth_liftP hf),point_liftP]
  rfl

theorem lap_add (hf : SmoothScalarAt f x) (hg : SmoothScalarAt g x) :
    lap (fun y => f y + g y) x = lap f x + lap g x :=
  lapAt_add (smooth_liftP hf) (smooth_liftP hg)

theorem transverse_pull (h : Presents F B) (hi : x ∈ (B.e i).source)
    (u : ℂ → ℝ) (hu : ContDiffAt ℝ ∞ u (B.t i x)) :
    lap (u ∘ B.t i) x = trans (B.t i) x * planarLap u (B.t i x) := by
  have ht := analytic_t (i := i) h (liftP_ne x) (by rwa [point_liftP])
  simpa only [point_liftP,lap,trans] using lap_pull (u := u) ht (by rwa [point_liftP])

theorem product (h : Presents F B) (hi : x ∈ (B.e i).source) (hf : SmoothScalarAt f x)
    (u : ℂ → ℝ) (hu : ContDiffAt ℝ ∞ u (B.t i x)) :
    lap (fun y => f y * u (B.t i y)) x =
      f x * lap (u ∘ B.t i) x + 2 * mixed (B.t i) f x (fderiv ℝ u (B.t i x)) +
        u (B.t i x) * lap f x := by
  have ht := analytic_t (i := i) h (liftP_ne x) (by rwa [point_liftP])
  simpa only [point_liftP,lap,mixed] using
    lapAt_product (u := u) (smooth_liftP hf) ht (by rwa [point_liftP])

def background (h : Presents F B) : Background B lap where
  b i := logFrame F (B.t i)
  a i := trans (B.t i)
  mass := mass F
  trace _ := -4 * twist d
  mixed i := mixed (B.t i)
  smooth_b _ _ hi := logFrame_smooth h hi
  change _ _ _ hi hj := frame_change h hi hj
  pos _ _ hi := trans_pos h hi
  cont_a _ _ hi := (trans_smooth h hi).continuousAt
  cont_mass := mass_cont F
  nonneg := mass_nonneg F
  smooth_trace _ := contMDiffAt_const
  mass_eq _ _ hi := length_eq h hi
  trace_eq _ _ hi := (trace_frame h hi).symm
  smooth _ _ := lap_smooth
  germ _ _ _ := lap_germ
  add _ _ _ := lap_add
  pull _ _ hi := transverse_pull h hi
  mixed_cont _ _ _ hi := mixed_cont h hi
  product _ _ _ hi := product h hi

end Levi.CP2.ConeMetric
