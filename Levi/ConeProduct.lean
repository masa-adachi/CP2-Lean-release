import Levi.ConeMetric

/-!
# Product and square rules in the cone metric

For a product with a transverse test function, represent the mixed term
as a continuous linear functional on the real differential of that test.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff

variable {v : Vec} {f g : P → ℝ} {u : ℂ → ℝ} {t : P → ℂ}

private theorem smooth_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : P → Y} (hw : ContDiffAt ℝ ∞ (w ∘ point) v) (j : Fin 3) :
    ContDiffAt ℝ ∞ (line w v j) 0 := by
  have h : ContDiffAt ℝ ∞ (w ∘ point) (axis v j 0) := by rwa [axis_zero]
  exact h.comp 0 ((axis_analytic v j 0).contDiffAt.restrict_scalars ℝ)

private theorem plan_add {h k : ℂ → ℝ} {x : ℂ}
    (hh : ContDiffAt ℝ ∞ h x) (hk : ContDiffAt ℝ ∞ k x) :
    planarLap (fun z => h z + k z) x = planarLap h x + planarLap k x := by
  have hd (a : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun w => h w + k w) z a) x =
      fderiv ℝ (fun z => fderiv ℝ h z a) x + fderiv ℝ (fun z => fderiv ℝ k z a) x := by
    have hv {g : ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g x) :
        DifferentiableAt ℝ (fun z => fderiv ℝ g z a) x :=
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [← fderiv_add (hv hh) (hv hk)]
    apply EventuallyEq.fderiv_eq
    filter_upwards [(hh.of_le (m := 1) (by simp)).eventually (by simp),
      (hk.of_le (m := 1) (by simp)).eventually (by simp)] with z hz kz
    rw [fderiv_add (hz.differentiableAt le_rfl) (kz.differentiableAt le_rfl)]
    rfl
  unfold planarLap
  rw [hd,hd,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  ring

private theorem plan_mul {h k : ℂ → ℝ} {x : ℂ}
    (hh : ContDiffAt ℝ ∞ h x) (hk : ContDiffAt ℝ ∞ k x) :
    planarLap (fun z => h z * k z) x = h x * planarLap k x +
      2 * (fderiv ℝ h x 1 * fderiv ℝ k x 1 +
           fderiv ℝ h x Complex.I * fderiv ℝ k x Complex.I) + k x * planarLap h x := by
  have hd (a : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun w => h w * k w) z a) x a =
      h x * fderiv ℝ (fun z => fderiv ℝ k z a) x a +
      2 * (fderiv ℝ h x a * fderiv ℝ k x a) +
      k x * fderiv ℝ (fun z => fderiv ℝ h z a) x a := by
    have hv {g : ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g x) :
        DifferentiableAt ℝ (fun z => fderiv ℝ g z a) x :=
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have he : (fun z => fderiv ℝ (fun w => h w * k w) z a) =ᶠ[𝓝 x]
        fun z => h z * fderiv ℝ k z a + k z * fderiv ℝ h z a := by
      filter_upwards [(hh.of_le (m := 1) (by simp)).eventually (by simp),
        (hk.of_le (m := 1) (by simp)).eventually (by simp)] with z hz kz
      rw [fderiv_mul (hz.differentiableAt le_rfl) (kz.differentiableAt le_rfl)]
      rfl
    have ah := hh.differentiableAt (by simp)
    have ak := hk.differentiableAt (by simp)
    rw [he.fderiv_eq, fderiv_add (ah.mul (hv hk)) (ak.mul (hv hh)),
      fderiv_mul ah (hv hk), fderiv_mul ak (hv hh)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  unfold planarLap
  rw [hd,hd]
  ring

theorem lapAt_add (hf : ContDiffAt ℝ ∞ (f ∘ point) v) (hg : ContDiffAt ℝ ∞ (g ∘ point) v) :
    lapAt (fun x => f x + g x) v = lapAt f v + lapAt g v := by
  unfold lapAt
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg (weight v * ·) (Finset.sum_congr rfl fun j _ =>
    plan_add (smooth_line hf j) (smooth_line hg j))

theorem gradSqAt_nonneg (f : P → ℝ) (v : Vec) : 0 ≤ gradSqAt f v :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

def crossAt (f g : P → ℝ) (v : Vec) : ℝ :=
  weight v * ∑ j : Fin 3, (fderiv ℝ (line f v j) 0 1 * fderiv ℝ (line g v j) 0 1 +
    fderiv ℝ (line f v j) 0 Complex.I * fderiv ℝ (line g v j) 0 Complex.I)

theorem lapAt_mul (hf : ContDiffAt ℝ ∞ (f ∘ point) v) (hg : ContDiffAt ℝ ∞ (g ∘ point) v) :
    lapAt (fun x => f x * g x) v =
      f (point v) * lapAt g v + 2 * crossAt f g v + g (point v) * lapAt f v := by
  have h (j : Fin 3) : planarLap (line (fun x => f x * g x) v j) 0 =
      f (point v) * planarLap (line g v j) 0 +
      2 * (fderiv ℝ (line f v j) 0 1 * fderiv ℝ (line g v j) 0 1 +
           fderiv ℝ (line f v j) 0 Complex.I * fderiv ℝ (line g v j) 0 Complex.I) +
      g (point v) * planarLap (line f v j) 0 := by
    simpa only [line_zero] using plan_mul (smooth_line hf j) (smooth_line hg j)
  unfold lapAt crossAt
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem lapAt_sq (hf : ContDiffAt ℝ ∞ (f ∘ point) v) :
    lapAt (fun x => f x * f x) v = 2 * f (point v) * lapAt f v + 2 * gradSqAt f v := by
  have h : crossAt f f v = gradSqAt f v := by simp only [crossAt, gradSqAt, dirSq, sq]
  rw [lapAt_mul hf hf, h]
  ring

/-- The contraction in one real direction along a complex coordinate line. -/
def mixedAxis (t : P → ℂ) (f : P → ℝ) (v : Vec) (j : Fin 3) (a : ℂ) :
    (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (line f v j) 0 a • ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ (line t v j) 0 a)

/-- Contract the differential of a transverse test against the gradient of a multiplier. -/
def mixedAt (t : P → ℂ) (f : P → ℝ) (v : Vec) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  weight v • ∑ j : Fin 3, (mixedAxis t f v j 1 + mixedAxis t f v j Complex.I)

theorem crossAt_comp (f : P → ℝ) (ht : AnalyticAt ℂ (t ∘ point) v)
    (hu : ContDiffAt ℝ ∞ u (t (point v))) :
    crossAt f (u ∘ t) v = mixedAt t f v (fderiv ℝ u (t (point v))) := by
  have h (j : Fin 3) (a : ℂ) : fderiv ℝ (line (u ∘ t) v j) 0 a =
      fderiv ℝ u (t (point v)) (fderiv ℝ (line t v j) 0 a) := by
    have hd : DifferentiableAt ℝ u (line t v j 0) := by
      rw [line_zero]
      exact hu.differentiableAt (by simp)
    have ht' := (smooth_line (ht.contDiffAt.restrict_scalars ℝ) j).differentiableAt (by simp)
    change fderiv ℝ (u ∘ line t v j) 0 a = _
    rw [fderiv_comp 0 hd ht', line_zero, ContinuousLinearMap.comp_apply]
  simp only [crossAt, mixedAt, mixedAxis, h, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul]

theorem lapAt_product (hf : ContDiffAt ℝ ∞ (f ∘ point) v)
    (ht : AnalyticAt ℂ (t ∘ point) v) (hu : ContDiffAt ℝ ∞ u (t (point v))) :
    lapAt (fun x => f x * u (t x)) v = f (point v) * lapAt (u ∘ t) v +
      2 * mixedAt t f v (fderiv ℝ u (t (point v))) + u (t (point v)) * lapAt f v := by
  have hg : ContDiffAt ℝ ∞ ((u ∘ t) ∘ point) v :=
    hu.comp (f := t ∘ point) v (ht.contDiffAt.restrict_scalars ℝ)
  rw [← crossAt_comp f ht hu]
  exact lapAt_mul hf hg

private theorem smooth_slope {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : P → Y} (hw : ContDiffAt ℝ ∞ (w ∘ point) v) (j : Fin 3) (a : ℂ) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (line w y j) 0 a) v := by
  have hx : ContDiffAt ℂ ∞ (fun p : Vec × ℂ => axis p.1 j p.2) (v,0) :=
    contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)
  have h : ContDiffAt ℝ ∞ (w ∘ point) (axis v j 0) := by rwa [axis_zero]
  have hj : ContDiffAt ℝ ∞ (Function.uncurry (fun y => line w y j)) (v,0) :=
    h.comp (g := w ∘ point) (f := fun p : Vec × ℂ => axis p.1 j p.2)
      (v,0) (hx.restrict_scalars ℝ)
  exact (hj.fderiv (g := fun _ => 0) (m := ∞) contDiffAt_const
    (by simp)).clm_apply contDiffAt_const

theorem mixedAt_smooth (hf : ContDiffAt ℝ ∞ (f ∘ point) v)
    (ht : AnalyticAt ℂ (t ∘ point) v) : ContDiffAt ℝ ∞ (mixedAt t f) v := by
  have hw : ContDiffAt ℝ ∞ weight v :=
    ContDiffAt.sum (f := fun j (w : Vec) => ‖w j‖ ^ 2)
      (fun j _ => (contDiff_apply ℝ ℂ j).contDiffAt.norm_sq ℂ)
  have hc : ContDiff ℝ ∞ (fun z : ℂ => ContinuousLinearMap.apply ℝ ℝ z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ) (n := ∞) (F := ((ℂ →L[ℝ] ℝ) →L[ℝ] ℝ)) (ContinuousLinearMap.apply ℝ ℝ)
  have h (j : Fin 3) (a : ℂ) : ContDiffAt ℝ ∞ (fun y => mixedAxis t f y j a) v :=
    (smooth_slope hf j a).smul (hc.contDiffAt.comp v
      (smooth_slope (ht.contDiffAt.restrict_scalars ℝ) j a))
  exact hw.smul (ContDiffAt.sum
    (f := fun j y => mixedAxis t f y j 1 + mixedAxis t f y j Complex.I)
    (fun j _ => (h j 1).add (h j Complex.I)))

theorem mixedAt_continuousAt (hf : ContDiffAt ℝ ∞ (f ∘ point) v)
    (ht : AnalyticAt ℂ (t ∘ point) v) : ContinuousAt (mixedAt t f) v :=
  (mixedAt_smooth hf ht).continuousAt

end Levi.CP2.ConeMetric
