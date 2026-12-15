import Levi.PencilSolved
import Levi.PencilContinueEquation

/-!
# The foliation and the metric in a bounded chart

Under the inversion w = s⁻¹ + a, the two coefficients of the pulled
back homogeneous form use the unit s^(d+2). The chart center s = 0 is
regular on every affine member of the pencil. All other contacts and
their simplicity are carried by this coordinate change.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P} {t a s : ℂ} {H U : ℂ × ℂ → ℝ}

def omittedFamily (F : Form d) (a : ℂ) (H : ℂ × ℂ → ℝ) : MetricFamily :=
  ⟨fun p => omittedP F p.1 a p.2,fun p => p.2 * F.A (omittedLift p.1 a p.2) 0,H⟩

def omittedW (a : ℂ) (p : ℂ × ℂ) := p.2⁻¹ + a

def omittedUnit (d : ℕ) (p : ℂ × ℂ) := p.2^(d+2)

private theorem lift_hol (a : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => omittedLift q.1 a q.2) p := by
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ => (![q.1,1,a] : Vec)) p := by
    apply AnalyticAt.pi (f := fun i (q : ℂ × ℂ) => ![q.1,1,a] i)
    intro i
    match i with
    | 0 => exact analyticAt_fst
    | 1 => exact analyticAt_const
    | 2 => exact analyticAt_const
  exact (analyticAt_snd.smul hb).add analyticAt_const

theorem omittedFamily_holP (F : Form d) (a : ℂ) (H : ℂ × ℂ → ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (omittedFamily F a H).P p := by
  have h (i : Fin 3) : AnalyticAt ℂ (fun q : ℂ × ℂ => F.A (omittedLift q.1 a q.2) i) p :=
    (F.analytic i _).comp (lift_hol a p)
  simp only [omittedFamily,omittedP,pairing,Fin.sum_univ_three]
  exact (((h 0).mul analyticAt_fst).add ((h 1).mul analyticAt_const)).add ((h 2).mul analyticAt_const)

theorem omittedFamily_holQ (F : Form d) (a : ℂ) (H : ℂ × ℂ → ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (omittedFamily F a H).Q p :=
  analyticAt_snd.mul ((F.analytic 0 _).comp (lift_hol a p))

theorem AtCenter.omittedP_zero_ne (h : AtCenter F) (t a : ℂ) : omittedP F t a 0 ≠ 0 := by
  have ht : F.A ![0,0,1] 0 = 0 := h.tangent
  have hr : F.A ![0,0,1] 1 ≠ 0 := h.regular
  have hv : F.A ![0,0,1] 2 = 0 := by simpa [Fin.sum_univ_three] using F.radial ![0,0,1]
  simpa [omittedP,omittedLift,pairing,Fin.sum_univ_three,ht,hv] using hr

theorem omittedP_eq (F : Form d) (t a : ℂ) (hs : s ≠ 0) :
    omittedP F t a s = -s^d * F.A ![t,1,s⁻¹+a] 2 := by
  have hw : s⁻¹ + a ≠ a := by simpa using inv_ne_zero hs
  have he := omitted_transition F t hw
  rw [flipCoord_deriv hw,flipCoord,flipUnit,add_sub_cancel_right,inv_inv] at he
  rw [he,inv_pow,inv_pow,pow_succ s (d+1),pow_succ s d]
  field_simp
  ring

theorem omittedP_zero_iff (F : Form d) (t a : ℂ) (hs : s ≠ 0) :
    omittedP F t a s = 0 ↔ F.A ![t,1,s⁻¹+a] 2 = 0 := by
  rw [omittedP_eq F t a hs,mul_eq_zero]
  simp [pow_ne_zero d hs]

private theorem omitted_deriv (hs : s ≠ 0) (h₀ : omittedP F t a s = 0)
    (hd : deriv ((affineFamily F U).p t) (s⁻¹+a) ≠ 0) :
    deriv (omittedP F t a) s ≠ 0 := by
  let f := (affineFamily F U).p t
  let g (x : ℂ) := x⁻¹ + a
  have hf : DifferentiableAt ℂ f (g s) :=
    (affine_diff F (t,g s) 2).comp (f := fun r => (t,r)) _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hg : HasDerivAt g (-(s^2)⁻¹) s := (hasDerivAt_inv hs).add_const a
  have he : omittedP F t a =ᶠ[𝓝 s] fun x => -x^d * (f ∘ g) x := by
    filter_upwards [continuousAt_id.eventually_ne hs] with x hx
    exact omittedP_eq F t a (show x ≠ 0 from hx)
  have h : f (g s) = 0 := (omittedP_zero_iff F t a hs).mp h₀
  rw [he.deriv_eq,((((hasDerivAt_id' s).pow d).neg).mul (hf.hasDerivAt.comp s hg)).deriv,
    Function.comp_apply,h,mul_zero,zero_add]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hs))
    (mul_ne_zero hd (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hs))))

theorem AtCenter.omitted_simple (h : AtCenter F) (a : ℂ) (H : ℂ × ℂ → ℝ)
    (ht : t ∉ badParameters F M) : SimpleSlice (omittedFamily F a H) t := by
  intro x hx
  have hn : x ≠ 0 := fun he => h.omittedP_zero_ne t a (he ▸ hx)
  exact omitted_deriv (U := H) hn (show omittedP F t a x = 0 from hx)
    (fun hd => ht (.inl ⟨_,(omittedP_zero_iff F t a hn).mp hx,hd⟩))

private theorem omittedW_diff (a : ℂ) {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    fderiv ℂ (omittedW a) p (0,1) = -(p.2^2)⁻¹ ∧
    fderiv ℂ (omittedW a) p (1,0) = 0 := by
  have hd := (((hasDerivAt_inv hp).add_const a).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℂ)))
  unfold omittedW
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp

private theorem omitted_coeff (F : Form d) (a : ℂ) (H U : ℂ × ℂ → ℝ)
    {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    (omittedFamily F a H).P p = omittedUnit d p *
      pullVertical (affineFamily F U) id (omittedW a) p ∧
    (omittedFamily F a H).Q p = omittedUnit d p *
      pullHorizontal (affineFamily F U) id (omittedW a) p := by
  have hw : p.2⁻¹ + a ≠ a := by simpa using inv_ne_zero hp
  have hl := omittedLift_eq p.1 hw
  rw [add_sub_cancel_right,inv_inv] at hl
  constructor
  · rw [pullVertical,(omittedW_diff a hp).1]
    change omittedP F p.1 a p.2 = p.2^(d+2) * (F.A ![p.1,1,p.2⁻¹+a] 2 * _)
    rw [omittedP_eq F _ _ hp,pow_succ _ (d+1),pow_succ _ d]
    field_simp
    ring
  · rw [pullHorizontal,(omittedW_diff a hp).2,deriv_id,mul_zero,zero_add,mul_one]
    change p.2 * F.A (omittedLift p.1 a p.2) 0 = p.2^(d+2) * F.A ![p.1,1,p.2⁻¹+a] 0
    rw [hl,F.hom,pow_succ _ (d+1)]
    ring

/-- The unit, the Jacobian of inversion and the reduced logarithm give
the full chart transition at every simple contact. -/
theorem omitted_switch (hs : s ≠ 0) (h₀ : omittedP F t a s = 0)
    (hd : deriv ((affineFamily F U).p t) (s⁻¹+a) ≠ 0)
    (hH : DifferentiableAt ℝ H (t,s)) (hU : DifferentiableAt ℝ U (t,s⁻¹+a))
    (he : ∀ᶠ x in 𝓝 s, U (t,x⁻¹+a) = pullSolution d a (fun r => H (t,r)) (x⁻¹+a)) :
    ChartTransition (omittedFamily F a H) (affineFamily F U) (t,s) id
      (omittedW a) (omittedUnit d) := by
  have hp : ∀ᶠ q in 𝓝 (t,s), q.2 ≠ 0 := continuousAt_snd.eventually_ne hs
  refine {
    base := analyticAt_id
    fiber := (analyticAt_snd.inv hs).add analyticAt_const
    unit := analyticAt_snd.pow _
    base_ne := by simp
    fiber_ne := ?_
    unit_ne := pow_ne_zero _ hs
    targetP := affine_diff F _ 2
    targetQ := affine_diff F _ 0
    sourceU := hH
    targetU := hU
    vertical := hp.mono fun _ h => (omitted_coeff F a H U h).1
    horizontal := hp.mono fun _ h => (omitted_coeff F a H U h).2
    contact := h₀
    simple := ?_
    density := ?_ }
  · rw [(omittedW_diff a (p := (t,s)) hs).1]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hs))
  · have h := (omittedFamily_holP F a H (t,s)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))
    rw [← h.deriv]
    exact omitted_deriv hs h₀ hd
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he,continuousAt_id.eventually_ne hs] with x hx hn
    change x ≠ 0 at hn
    have hu : U (t,x⁻¹+a) = H (t,x) + Real.log ‖x^(d+2)‖ := by
      simpa only [pullSolution,flipUnit,flipCoord,add_sub_cancel_right,inv_inv,
        inv_pow,norm_inv,Real.log_inv,sub_neg_eq_add] using hx
    have hv := (omitted_coeff F a H U (p := (t,x)) hn).1
    simp only [MetricFamily.ρ,MetricFamily.p,hv]
    simp only [pullVertical,fiberChart,id_eq,
      omittedUnit,omittedFamily,affineFamily,omittedW,hu,norm_mul,Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (pow_ne_zero (d+2) hn))]
    ring

/-- Away from the center, differentiability of the reduced scalar in the
bounded chart implies joint differentiability in the affine chart. -/
theorem SolvedPencil.unflip_diff (S : SolvedPencil F M) (a : ℂ) {p : ℂ × ℂ}
    (hp : p.2 ≠ 0) (hd : DifferentiableAt ℝ (S.localU a) p) :
    DifferentiableAt ℝ S.U (p.1,p.2⁻¹+a) := by
  let q := (p.1,p.2⁻¹+a)
  let f (r : ℂ × ℂ) := (r.1,flipCoord a r.2)
  have hw : q.2 ≠ a := by simpa [q] using inv_ne_zero hp
  have hf : AnalyticAt ℂ f q := analyticAt_fst.prod ((flipCoord_hol hw).comp analyticAt_snd)
  have he : f q = p := by simp [f,q,flipCoord]
  have hd' : DifferentiableAt ℝ (S.localU a) (f q) := by rwa [he]
  have hn : flipUnit d a q.2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
  have hu : AnalyticAt ℂ (flipUnit d a) q.2 := (analyticAt_id.sub analyticAt_const).pow _
  have hl : ContDiffAt ℝ 1 (fun z => Real.log ‖flipUnit d a z‖) q.2 :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  apply ((hd'.comp q (hf.differentiableAt.restrictScalars ℝ)).sub
    ((hl.differentiableAt le_rfl).comp q differentiableAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually_ne hw] with z hz
  have hz' : z.2 - a ≠ 0 := sub_ne_zero.mpr hz
  simp [Function.comp_apply,f,localU,flipCoord,hz']

end Levi.ConePencil
