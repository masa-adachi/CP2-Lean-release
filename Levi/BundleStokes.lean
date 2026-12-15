import Levi.BundleWedge
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Compactly supported Stokes formula on an affine chart

The primitive is a ∧ db.  Its exterior derivative in four fixed directions
is da ∧ db, since the mixed second derivatives of b commute.  Compact
support of a suffices for the integral of each directional derivative to
vanish.
-/

noncomputable section
namespace Levi.CP2.Bundle
open MeasureTheory
open scoped ContDiff

namespace AffineStokes

variable {a b : One PlanePair}

private theorem eval_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : PlanePair → PlanePair →L[ℝ] Y} {x : PlanePair}
    (hf : DifferentiableAt ℝ f x) (u v : PlanePair) :
    fderiv ℝ (fun y => f y u) x v = fderiv ℝ f x v u := by
  rw [(hf.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]

private def term (a b : One PlanePair) (u v w x : PlanePair) :=
  a x u * dOne b x v w

private theorem term_smooth (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (u v w : PlanePair) : ContDiff ℝ ∞ (term a b u v w) := by
  have hd (i j : PlanePair) : ContDiff ℝ ∞ (fun x => fderiv ℝ b x i j) :=
    ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
  exact (ha.clm_apply (contDiff_const (c := u))).mul ((hd v w).sub (hd w v))

private theorem term_deriv (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (u v w x t : PlanePair) :
    fderiv ℝ (term a b u v w) x t =
      fderiv ℝ a x t u * dOne b x v w + a x u *
        (fderiv ℝ (fderiv ℝ b) x t v w - fderiv ℝ (fderiv ℝ b) x t w v) := by
  have hd := (hb.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (i : PlanePair) : DifferentiableAt ℝ (fun y => fderiv ℝ b y i) x :=
    hd.clm_apply (differentiableAt_const _)
  have hf (i j : PlanePair) : DifferentiableAt ℝ (fun y => fderiv ℝ b y i j) x :=
    (he i).clm_apply (differentiableAt_const _)
  have hg := ha.differentiable (by simp) x
  have hu : DifferentiableAt ℝ (fun y => a y u) x := hg.clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun y => a y u * (fderiv ℝ b y v w - fderiv ℝ b y w v)) x t = _
  rw [fderiv_mul hu ((hf v w).sub (hf w v)),fderiv_sub (hf v w) (hf w v)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,eval_deriv hg,eval_deriv (he _),eval_deriv hd,
    dOne,ContinuousLinearMap.flip_apply]
  ring

private def flux (a b : One PlanePair) (u v w x : PlanePair) :=
  term a b u v w x - term a b v u w x + term a b w u v x

private def fluxDeriv (a b : One PlanePair) (t u v w x : PlanePair) :=
  fderiv ℝ (flux a b u v w) x t

private theorem flux_expand (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (t u v w x : PlanePair) :
    fluxDeriv a b t u v w x = fderiv ℝ (term a b u v w) x t -
      fderiv ℝ (term a b v u w) x t + fderiv ℝ (term a b w u v) x t := by
  have h (i j k : PlanePair) := (term_smooth ha hb i j k).differentiable (by simp) x
  unfold fluxDeriv flux
  rw [fderiv_add ((h u v w).sub (h v u w)) (h w u v),fderiv_sub (h u v w) (h v u w)]
  rfl

private theorem exterior (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (t u v w x : PlanePair) :
    wedge (dOne a x) (dOne b x) t u v w =
      (fluxDeriv a b t u v w x - fluxDeriv a b u t v w x) -
      (fluxDeriv a b w t u v x - fluxDeriv a b v t u w x) := by
  have hs := (hb.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  simp only [wedge,flux_expand ha hb,term_deriv ha hb,dOne,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,
    hs t u,hs t v,hs t w,hs u v,hs u w,hs v w]
  ring

private def Vanishes (f : PlanePair → ℂ) :=
  Integrable f volume ∧ (∫ x, f x ∂volume) = 0

private theorem Vanishes.sub {f g : PlanePair → ℂ} (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2,sub_zero]⟩

private theorem flux_integral (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport a) (t u v w : PlanePair) : Vanishes (fluxDeriv a b t u v w) := by
  have hf : ContDiff ℝ ∞ (flux a b u v w) :=
    ((term_smooth ha hb u v w).sub (term_smooth ha hb v u w)).add (term_smooth ha hb w u v)
  have hs : HasCompactSupport (flux a b u v w) := by
    apply hc.mono
    intro y hy h0
    exact hy (by simp [flux,term,h0])
  have hi : Integrable (fluxDeriv a b t u v w) volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := t))).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ t)
  letI : (volume : Measure PlanePair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure PlanePair)) (f := fun _ => (1:ℂ)) (g := flux a b u v w) (v := t)
    (by simp) (by simpa [fluxDeriv] using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (differentiable_const _) (hf.differentiable (by simp))
  exact ⟨hi,by simpa [fluxDeriv] using hz⟩

private theorem wedge_integral (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport a) (t u v w : PlanePair) :
    Vanishes (fun x => wedge (dOne a x) (dOne b x) t u v w) := by
  simp only [exterior ha hb]
  have h := flux_integral ha hb hc
  exact ((h t u v w).sub (h u t v w)).sub ((h w t u v).sub (h v t u w))

end AffineStokes

/-- The affine integral of the real top-degree pairing vanishes by Stokes. -/
theorem affine_stokes {a b : One PlanePair} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport a) : (∫ z, topPair a b z ∂volume) = 0 := by
  have h := AffineStokes.wedge_integral ha hb hc (1,0) (Complex.I,0) (0,1) (0,Complex.I)
  unfold topPair top
  rw [integral_neg]
  exact (congrArg Neg.neg (integral_re h.1)).trans (by rw [h.2,map_zero,neg_zero])

end Levi.CP2.Bundle
