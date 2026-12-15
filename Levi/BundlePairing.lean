import Levi.BundleRegular

/-!
# Subtraction of curvature forms and the induced pairing

For the reference form a and the correction b the curvature square of
a − b is the reference square minus the two pairings of b with a and a − b.
-/
noncomputable section
namespace Levi.CP2.Bundle

theorem dOne_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : One X} {x : X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dOne (f-g) x = dOne f x - dOne g x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp only [dOne,Pi.sub_def,fderiv_sub hf hg,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply]
  abel

theorem chartForm_sub (a b : One Vec) (i : Fin 3) :
    chartForm (a-b) i = chartForm a i - chartForm b i := by
  funext z
  refine ContinuousLinearMap.ext fun v => ?_
  rfl

variable {a b : One Vec}

theorem smooth_sub (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b) :
    SmoothOff ∅ (a-b) :=
  fun v hv hx => (ha v hv hx).sub (hb v hv hx)

theorem dOne_chartForm_sub (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b)
    (i : Fin 3) (z : PlanePair) :
    dOne (chartForm (a-b) i) z = dOne (chartForm a i) z - dOne (chartForm b i) z := by
  rw [chartForm_sub]
  exact dOne_sub ((chartForm_smooth ha i).differentiable (by simp) z)
    ((chartForm_smooth hb i).differentiable (by simp) z)

theorem compatible_sub (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b)
    (ca : Compatible a) (cb : Compatible b) : Compatible (a-b) := by
  intro i z hz u v
  simp only [dOne_chartForm_sub ha hb,ContinuousLinearMap.sub_apply,ca i z hz,cb i z hz]

private theorem top_sub_left (A B C : Two PlanePair) :
    top (A-B) C = top A C - top B C := by
  simp only [top,wedge,ContinuousLinearMap.sub_apply]
  ring

private theorem pair_symm (f g : One PlanePair) (z : PlanePair) :
    topPair f g z = topPair g f z := by
  have h (A B : Two PlanePair) : top A B = top B A := by
    unfold top wedge
    ring
  rw [topPair,topPair,h]

private theorem pair_sub_left (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b)
    (i : Fin 3) (g : One PlanePair) (z : PlanePair) :
    topPair (chartForm (a-b) i) g z =
      topPair (chartForm a i) g z - topPair (chartForm b i) g z := by
  simp only [topPair,dOne_chartForm_sub ha hb,top_sub_left,Complex.sub_re]
  ring

theorem glued_sub_square {p q r : P → ℝ} (ha : SmoothOff ∅ a) (hb : SmoothOff ∅ b)
    (hp : Glued a a p) (hq : Glued b a q) (hr : Glued b (a-b) r) :
    Glued (a-b) (a-b) (fun x => p x - q x - r x) := by
  intro i z
  rw [pair_sub_left ha hb,pair_symm (chartForm a i),pair_sub_left ha hb,
    hp i z,hq i z,hr i z,mul_sub,mul_sub]

end Levi.CP2.Bundle
