import Levi.PencilSlices
import Levi.PencilBoundary

/-!
# Rescaled gradient bounds for the variation flux

On a pair of nested discs away from the divisor, the size bounds on the
density and (5) give both derivative estimates needed in Green's formula.
We use the planar estimate first on the log density and the variation,
then on its antiholomorphic derivative using the differentiated equation.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Filter Topology Metric Levi.Transverse Levi.CP2.ConeMetric
open scoped ContDiff
open private planar_estimate PlanarEstimate from Levi.PencilBoundary

namespace CollarEstimate

private def lapC (f : ℂ → ℂ) (w : ℂ) :=
  fderiv ℝ (fderiv ℝ f) w 1 1 + fderiv ℝ (fderiv ℝ f) w I I

private theorem mixed {w : ℂ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f w) :
    lapC f w = 4 * dz (dbar f) w ∧ lapC f w = 4 * dbar (dz f) w := by
  have hs := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hd := ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl).hasFDerivAt
  have h (v : ℂ) := hd.clm_apply (hasFDerivAt_const v w)
  have ha := (((h 1).add ((h I).const_mul I)).mul_const ((2:ℂ)⁻¹)).fderiv
  have hb := (((h 1).sub ((h I).const_mul I)).mul_const ((2:ℂ)⁻¹)).fderiv
  unfold lapC dz dbar
  simp only [div_eq_mul_inv, ha, hb, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,map_zero,zero_add]
  rw [hs I 1]
  constructor <;> ring_nf <;> rw [I_sq] <;> ring

private theorem projected {w : ℂ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f w)
    (p : ℂ →L[ℝ] ℝ) : planarLap (p ∘ f) w = p (lapC f w) := by
  have hd := ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl).hasFDerivAt
  have h (v : ℂ) := p.hasFDerivAt.comp w (hd.clm_apply (hasFDerivAt_const v w))
  have he (v : ℂ) : (fun z => fderiv ℝ (p ∘ f) z v) =ᶠ[𝓝 w]
      p ∘ (fun z => fderiv ℝ f z v) := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
    rw [(p.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  rw [planarLap,(he 1).fderiv_eq,(he I).fderiv_eq,(h 1).fderiv,(h I).fderiv]
  simp [lapC]

private theorem real_est {L R M : ℝ} (est : PlanarEstimate L) {f : ℂ → ℝ} {w : ℂ}
    (hr : 0 < R) (hm : 0 ≤ M)
    (h : ∀ v ∈ ball w R, ContDiffAt ℝ ∞ f v ∧ |f v| ≤ M ∧ |planarLap f v| * R ^ 2 ≤ M) :
    ‖fderiv ℝ f w‖ * R ≤ L * M := by
  let g := fun v => w + v
  have hg (x : ℂ) : HasDerivAt g 1 x := (hasDerivAt_id' x).const_add w
  have he : ‖fderiv ℝ (f ∘ g) 0‖ ≤ L * (M / R ^ 2) * R := by
    apply est hr (by positivity)
    intro v hv
    have hm' : g v ∈ ball w R := by simpa [mem_ball,g,dist_eq_norm] using hv
    obtain ⟨hs,hf,hl⟩ := h _ hm'
    have ha : AnalyticAt ℂ g v := analyticAt_const.add analyticAt_id
    refine ⟨hs.comp _ (ha.contDiffAt.restrict_scalars ℝ), ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ (by positivity : R ^ 2 ≠ 0)]
    rw [lap_comp (hs.of_le (WithTop.coe_le_coe.mpr le_top)) ha,(hg v).deriv,norm_one,one_pow,one_mul]
    exact (le_div_iff₀ (by positivity)).mpr hl
  have hf : DifferentiableAt ℝ f (g 0) := by
    simp only [g,add_zero]
    exact (h _ (mem_ball_self hr)).1.differentiableAt (by simp)
  have hc := hf.hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add w)
  change HasFDerivAt (f ∘ g) _ 0 at hc
  rw [hc.fderiv] at he
  simp only [g,add_zero,ContinuousLinearMap.comp_id] at he
  exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by field_simp; ring)

private theorem complex_est {L R M : ℝ} (est : PlanarEstimate L) (hL : 0 < L)
    {f : ℂ → ℂ} {w : ℂ} (hr : 0 < R) (hm : 0 ≤ M)
    (h : ∀ v ∈ ball w R, ContDiffAt ℝ ∞ f v ∧ ‖f v‖ ≤ M ∧ ‖lapC f v‖ * R ^ 2 ≤ M) :
    ‖fderiv ℝ f w‖ * R ≤ 2 * L * M := by
  have hb (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (a : ℂ) :
      |p (fderiv ℝ f w a)| ≤ L * M / R * ‖a‖ := by
    have hd : ‖fderiv ℝ (p ∘ f) w‖ ≤ L * M / R := by
      apply (le_div_iff₀ hr).mpr
      apply real_est est hr hm
      intro v hv
      obtain ⟨hs,hf,hl⟩ := h v hv
      refine ⟨p.contDiff.contDiffAt.comp v hs,(hp _).trans hf,?_⟩
      rw [projected hs]
      exact (mul_le_mul_of_nonneg_right (hp _) (sq_nonneg _)).trans hl
    have hf := (h _ (mem_ball_self hr)).1.differentiableAt (by simp)
    rw [(p.hasFDerivAt.comp w hf.hasFDerivAt).fderiv] at hd
    exact (ContinuousLinearMap.le_of_opNorm_le _ hd a)
  apply (le_div_iff₀ hr).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add
    (hb reCLM abs_re_le_norm a) (hb imCLM abs_im_le_norm a)).trans_eq (by ring))

open private bar_le_deriv from Levi.PencilSlices

private def potential (u : ℂ → ℝ) (v : ℂ) : ℂ :=
  Complex.ofReal (2 * Real.exp (2 * u v))

private theorem potential_norm (u : ℂ → ℝ) (v : ℂ) :
    ‖potential u v‖ = 2 * Real.exp (2 * u v) := by
  rw [potential, norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

private theorem potential_diff {w : ℂ} {u : ℂ → ℝ} (h : DifferentiableAt ℝ u w) :
    DifferentiableAt ℝ (potential u) w ∧
    ‖dbar (potential u) w‖ ≤ 2 * ‖potential u w‖ * ‖fderiv ℝ u w‖ := by
  have hf := ofRealCLM.hasFDerivAt.comp w (((h.hasFDerivAt.const_mul 2).exp).const_mul 2)
  refine ⟨hf.differentiableAt,(bar_le_deriv _ _).trans ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖fderiv ℝ (ofRealCLM ∘ fun x => 2 * Real.exp (2 * u x)) w a‖ ≤ _
  rw [hf.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply,norm_real,potential_norm]
  simp only [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hb := (fderiv ℝ u w).le_opNorm a
  rw [Real.norm_eq_abs] at hb
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb zero_lt_two.le) (Real.exp_pos (2 * u w)).le)
    zero_lt_two.le).trans_eq (by ring)

end CollarEstimate

namespace MetricFamily
open private bar_le_deriv from Levi.PencilSlices
open CollarEstimate

/-- Interior hypotheses and size control at a fixed scale. The height in
both inequalities is that of the disc center. -/
structure DiscControl (F : MetricFamily) (z v : ℂ) (y C : ℝ) : Prop where
  interior : F.Interior z v
  away : F.p z v ≠ 0
  smoothU : ContDiffAt ℝ ∞ (fun a => F.U (z,a)) v
  smoothR : ContDiffAt ℝ ∞ (F.r z) v
  smoothBar : ContDiffAt ℝ ∞ (F.rb z) v
  hyperbolic : |Real.log y + Real.log (F.ρ z v)| ≤ C
  small : ‖F.r z v‖ ≤ C * y

variable {F : MetricFamily} {z w v : ℂ} {C L y : ℝ}
namespace DiscControl

private def u (F : MetricFamily) (z v : ℂ) := Real.log (F.ρ z v)
private def K (C : ℝ) := 2 * Real.exp (2 * C)
private theorem Kpos (C) : 0 < K C := by unfold K; positivity

private theorem log_eq (h : F.DiscControl z v y C) :
    ContDiffAt ℝ ∞ (u F z) v ∧ planarLap (u F z) v = 4 * F.ρ z v ^ 2 := by
  have hp : AnalyticAt ℂ (F.p z) v :=
    h.interior.holP.comp (analyticAt_const.prod analyticAt_id)
  have hn := h.away
  refine ⟨?_,log_density_lap hp hn h.smoothU h.interior.curvature.self_of_nhds.2⟩
  exact (((hp.contDiffAt.restrict_scalars ℝ).norm ℂ hn).mul h.smoothU.exp).log
    (mul_ne_zero (norm_ne_zero_iff.mpr hn) (Real.exp_pos _).ne')

private theorem positive (h : F.DiscControl z v y C) : 0 < F.ρ z v :=
  mul_pos (norm_pos_iff.mpr h.away) (Real.exp_pos _)

private theorem potential_eq (h : F.DiscControl z v y C) :
    potential (u F z) v = 2 * (F.ρ z v : ℂ) ^ 2 := by
  rw [potential,u,two_mul (Real.log _),Real.exp_add,Real.exp_log h.positive]
  push_cast
  ring

private theorem scaled (h : F.DiscControl z v y C) (hy : 0 < y) :
    ‖potential (u F z) v‖ * y ^ 2 ≤ K C := by
  have hx := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_le.mp h.hyperbolic).2 zero_lt_two.le)
  rw [mul_add,Real.exp_add,two_mul (Real.log y),Real.exp_add,Real.exp_log hy] at hx
  rw [potential_norm,u]
  unfold K
  exact (show _ = 2 * (y * y * Real.exp (2 * Real.log (F.ρ z v))) by ring).trans_le
    (mul_le_mul_of_nonneg_left hx zero_lt_two.le)

private theorem equation (h : F.DiscControl z v y C) :
    dbar (F.r z) v = F.rb z v ∧ dz (F.rb z) v = potential (u F z) v * F.r z v := by
  rw [h.potential_eq]
  exact (h.interior.equation.equation_6 h.away).2.2

private def A (C L : ℝ) := L * (C + 2 * K C)
private def B (C L : ℝ) := 2 * L * (C + 4 * K C * C)
private def E (C L : ℝ) := B C L + 4 * (K C * B C L + C * (2 * K C * A C L))

private theorem first (est : PlanarEstimate L) (hL : 0 < L) (hc : 0 ≤ C) (hy : 0 < y)
    (h : ∀ v ∈ ball w y, F.DiscControl z v y C) :
    ‖fderiv ℝ (u F z) w‖ * y ≤ A C L ∧ ‖fderiv ℝ (F.r z) w‖ ≤ B C L := by
  have hk := Kpos C
  constructor
  · unfold A
    rw [← fderiv_const_add (f := u F z) (Real.log y)]
    apply real_est est hy (by positivity)
    intro v hv
    have H := h v hv
    refine ⟨contDiffAt_const.add H.log_eq.1,
      H.hyperbolic.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    rw [planarLap_const_add,H.log_eq.2,abs_of_nonneg (by positivity)]
    have hs := H.scaled hy
    rw [H.potential_eq,norm_mul,Complex.norm_ofNat,norm_pow,norm_real,Real.norm_eq_abs,
      abs_of_pos H.positive] at hs
    linarith
  · apply le_of_mul_le_mul_right _ hy
    rw [B,mul_assoc]
    apply complex_est est hL hy (by positivity)
    intro v hv
    have H := h v hv
    have he : dbar (F.r z) =ᶠ[𝓝 v] F.rb z := by
      filter_upwards [isOpen_ball.mem_nhds hv] with a ha
      exact (h a ha).equation.1
    refine ⟨H.smoothR,H.small.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hy.le),?_⟩
    rw [(mixed H.smoothR).1,dz_congr he,H.equation.2,norm_mul,norm_mul,
      Complex.norm_ofNat]
    calc
      _ = 4 * ((‖potential (u F z) v‖ * y ^ 2) * ‖F.r z v‖) := by ring
      _ ≤ 4 * (K C * (C * y)) := by gcongr; exact H.scaled hy; exact H.small
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_of_le (by positivity) (by ring_nf; exact le_rfl)

private theorem second (est : PlanarEstimate L) (hL : 0 < L) (hc : 0 ≤ C) (hy : 0 < y)
    (h : ∀ v ∈ ball w (2*y), F.DiscControl z v y C) :
    ‖fderiv ℝ (F.r z) w‖ ≤ B C L ∧
    ‖fderiv ℝ (F.rb z) w‖ * y ≤ 2 * L * E C L := by
  have hk := Kpos C
  have ha : 0 ≤ A C L := by unfold A; positivity
  have hb : 0 ≤ B C L := by unfold B; positivity
  have hh (v : ℂ) (hv : v ∈ ball w y) : ∀ a ∈ ball v y, F.DiscControl z a y C := by
    intro a hav
    apply h _ (mem_ball.mpr ?_)
    rw [two_mul]
    exact (dist_triangle _ v _).trans_lt (add_lt_add (mem_ball.mp hav) (mem_ball.mp hv))
  refine ⟨(first est hL hc hy (hh w (mem_ball_self hy))).2,?_⟩
  apply complex_est est hL hy (by unfold E; positivity)
  intro v hv
  have H := hh v hv v (mem_ball_self hy)
  obtain ⟨hu,hr⟩ := first est hL hc hy (hh v hv)
  have hrb : ‖F.rb z v‖ ≤ B C L := by
    rw [← H.equation.1]
    exact (bar_le_deriv _ _).trans hr
  refine ⟨H.smoothBar,hrb.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  have he : dz (F.rb z) =ᶠ[𝓝 v] fun a => potential (u F z) a * F.r z a := by
    filter_upwards [ball_mem_nhds v hy] with a hav
    exact (hh v hv a hav).equation.2
  obtain ⟨hd,hd'⟩ := potential_diff (H.log_eq.1.differentiableAt (by simp))
  have hs := H.scaled hy
  have hs' : ‖dbar (potential (u F z)) v‖ * y ^ 3 ≤ 2 * K C * A C L := by
    calc
      _ ≤ (2 * ‖potential (u F z) v‖ * ‖fderiv ℝ (u F z) v‖) * y ^ 3 :=
        mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = 2 * (‖potential (u F z) v‖ * y ^ 2) * (‖fderiv ℝ (u F z) v‖ * y) := by ring
      _ ≤ _ := by gcongr
  rw [(mixed H.smoothBar).2,dbar_congr he,dbar_mul hd (H.smoothR.differentiableAt (by simp)),
    H.equation.1,norm_mul,Complex.norm_ofNat]
  apply le_add_of_nonneg_of_le hb
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)).trans
  rw [norm_mul,norm_mul,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · rw [mul_right_comm]
    exact mul_le_mul hs hrb (norm_nonneg _) hk.le
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.small
      (norm_nonneg _)) (sq_nonneg _)).trans
    exact (show _ = C * (‖dbar (potential (u F z)) v‖ * y ^ 3) by ring).trans_le
      (mul_le_mul_of_nonneg_left hs' hc)

end DiscControl

open DiscControl

/-- On the two concentric discs, (5) and the two-sided density estimate
imply the two rescaled derivative bounds of §4. -/
theorem disc_derivatives (C : ℝ) (hc : 0 ≤ C) :
    ∃ M : ℝ, C ≤ M ∧ ∀ {F : MetricFamily} {z w : ℂ} {y : ℝ}, 0 < y →
      (∀ v ∈ ball w (2*y), F.DiscControl z v y C) →
      ‖fderiv ℝ (F.r z) w‖ ≤ M ∧ ‖fderiv ℝ (F.rb z) w‖ ≤ M / y := by
  obtain ⟨L,hL,est⟩ := planar_estimate flat_gradient
  refine ⟨max C (max (B C L) (2 * L * E C L)),le_max_left _ _,?_⟩
  intro F z w y hy h
  obtain ⟨hr,hb⟩ := second est hL hc hy h
  exact ⟨hr.trans (le_max_of_le_right (le_max_left _ _)), (le_div_iff₀ hy).mpr
    (hb.trans (le_max_of_le_right (le_max_right _ _)))⟩

/-- A sufficient condition for the flux estimates using only zeroth-order
bounds on discs contained in the collar. The scale can be any small fixed
multiple of the geometric height. -/
def Collar.of_discs {D : Set ℂ} {x : ℂ} (y : ℂ → ℝ)
    (ht : Tendsto y (𝓝[D] x) (𝓝 0)) (hc : 0 ≤ C)
    (h : ∀ᶠ w in 𝓝[D] x, 0 < y w ∧
      ∀ v ∈ ball w (2 * y w), F.DiscControl z v (y w) C) : Collar F z x D := by
  have H := (disc_derivatives C hc).choose_spec
  refine ⟨y,ht,_,hc.trans H.1,?_⟩
  filter_upwards [h] with w hw
  have hy := hw.1
  have hs := (hw.2 w (mem_ball_self (by positivity))).small
  exact ⟨hy,hs.trans (mul_le_mul_of_nonneg_right H.1 hy.le),H.2 hy hw.2⟩


open private curl_analytic from Levi.PencilFiber

theorem Interior.regularBar_smooth (hi : F.Interior z v)
    (hu : ContDiffAt ℝ ∞ (fun a => F.U (z,a)) v)
    (hz : ContDiffAt ℝ ∞ (baseU F.U z) v) :
    ContDiffAt ℝ ∞ (F.rb z) v := by
  have ha : AnalyticAt ℂ (F.p z) v := hi.holP.comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticAt ℂ (F.q z) v := hi.holQ.comp (analyticAt_const.prod analyticAt_id)
  have ha' : ContDiffAt ℝ ∞ (F.p z) v := ha.contDiffAt.restrict_scalars ℝ
  have hb' : ContDiffAt ℝ ∞ (F.q z) v := hb.contDiffAt.restrict_scalars ℝ
  have hu' : ContDiffAt ℝ ∞ (F.u z) v := ofRealCLM.contDiff.contDiffAt.comp v hu
  have hd := hz.fderiv_right (m := ∞) (WithTop.coe_le_coe.mpr le_top)
  have he : ContDiffAt ℝ ∞ (dbar (baseU F.U z)) v :=
    ((hd.clm_apply (contDiffAt_const (c := (1:ℂ)))).add
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const))).div_const 2
  exact he.sub ((hb'.mul (conjCLE.contDiff.contDiffAt.comp v ha')).mul
      (contDiffAt_const.mul hu').cexp)

/-- Only the smooth fiber jets of U and its base derivative are needed
for the interior regularity used above. -/
theorem DiscControl.of_jets (hi : F.Interior z v) (hp : F.p z v ≠ 0)
    (hu : ContDiffAt ℝ ∞ (fun a => F.U (z,a)) v)
    (hz : ContDiffAt ℝ ∞ (baseU F.U z) v)
    (hρ : |Real.log y + Real.log (F.ρ z v)| ≤ C)
    (hr : ‖F.r z v‖ ≤ C * y) : F.DiscControl z v y C := by
  have ha : AnalyticAt ℂ (F.p z) v := hi.holP.comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticAt ℂ (F.q z) v := hi.holQ.comp (analyticAt_const.prod analyticAt_id)
  have hs : AnalyticAt ℂ (F.curl z) v :=
    (curl_analytic hi.equation id).comp (analyticAt_const.prod analyticAt_id)
  have ha' : ContDiffAt ℝ ∞ (F.p z) v := ha.contDiffAt.restrict_scalars ℝ
  have hb' : ContDiffAt ℝ ∞ (F.q z) v := hb.contDiffAt.restrict_scalars ℝ
  have hu' : ContDiffAt ℝ ∞ (F.u z) v := ofRealCLM.contDiff.contDiffAt.comp v hu
  have hw : ContDiffAt ℝ ∞ (fiberU F.U z) v := by
    have hd := hu'.fderiv_right (m := ∞) (WithTop.coe_le_coe.mpr le_top)
    exact ((hd.clm_apply (contDiffAt_const (c := (1:ℂ)))).sub
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const))).div_const 2
  refine ⟨hi,hp,hu,?_,hi.regularBar_smooth hu hz,hρ,hr⟩
  · unfold r variation
    simp only [div_eq_mul_inv]
    exact (hz.sub ((hb'.mul (ha'.inv hp)).mul hw)).add
      ((hs.contDiffAt.restrict_scalars ℝ).mul ((contDiffAt_const.mul ha').inv
        (mul_ne_zero (by norm_num) hp)))

private theorem resize {d ρ : ℝ} (hy : 0 < y) (hc : 0 ≤ C) (h₁ : y ≤ d)
    (h₂ : d ≤ 6 * y) (hρ : |Real.log d + Real.log ρ| ≤ C) (hr : ‖v‖ ≤ C * d) :
    |Real.log y + Real.log ρ| ≤ 6*C + Real.log 6 ∧ ‖v‖ ≤ (6*C + Real.log 6) * y := by
  have h6 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)
  have h₃ := Real.log_le_log (hy.trans_le h₁) h₂
  rw [Real.log_mul (by norm_num) hy.ne'] at h₃
  constructor
  · obtain ⟨hl,hu⟩ := abs_le.mp hρ
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_log hy h₁]⟩
  · exact hr.trans ((mul_le_mul_of_nonneg_left h₂ hc).trans
      (by nlinarith [mul_nonneg h6 hy.le]))

/-- The geometric version uses the distance to the complement. It suffices
to control the quantities at each point in a relative neighborhood. -/
def Collar.of_distance {D : Set ℂ} {x : ℂ} (ho : IsOpen D) (hx : x ∉ D) (hc : 0 ≤ C)
    (h : ∀ᶠ v in 𝓝[D] x, F.Interior z v ∧ F.p z v ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun a => F.U (z,a)) v ∧ ContDiffAt ℝ ∞ (baseU F.U z) v ∧
      |Real.log (infDist v Dᶜ) + Real.log (F.ρ z v)| ≤ C ∧
      ‖F.r z v‖ ≤ C * infDist v Dᶜ) : Collar F z x D := by
  have ht : Tendsto (fun w => infDist w Dᶜ / 4) (𝓝[D] x) (𝓝 0) := by
    simpa only [infDist_zero_of_mem (show x ∈ Dᶜ from hx),zero_div] using
      ((continuous_infDist_pt Dᶜ).continuousWithinAt (x := x) (s := D)).tendsto.div_const 4
  refine Collar.of_discs _ ht (C := 6*C + Real.log 6)
    (add_nonneg (by positivity) (Real.log_nonneg (by norm_num))) ?_
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds x (half_pos hε))] with w hw hw'
  have hd := (ho.isClosed_compl.not_mem_iff_infDist_pos
    (s := Dᶜ) ⟨x,hx⟩).mp (show w ∉ Dᶜ from fun hn => hn hw)
  refine ⟨by positivity,?_⟩
  intro v hv
  have hv' := mem_ball.mp hv
  have hvD : v ∈ D := ball_infDist_compl_subset (mem_ball.mpr (by linarith))
  have hvV : v ∈ V := by
    apply hb (mem_ball.mpr _)
    have hl : infDist w Dᶜ ≤ dist w x := infDist_le_dist_of_mem hx
    exact (dist_triangle v w x).trans_lt (by linarith [mem_ball.mp hw'])
  obtain ⟨hi,hp,hu,hz,hρ,hr⟩ := hsub (show v ∈ V ∩ D from ⟨hvV,hvD⟩)
  have hl : infDist w Dᶜ ≤ infDist v Dᶜ + dist w v := infDist_le_infDist_add_dist
  have hu' : infDist v Dᶜ ≤ infDist w Dᶜ + dist v w := infDist_le_infDist_add_dist
  rw [dist_comm] at hl
  obtain ⟨hρ',hr'⟩ := resize (y := infDist w Dᶜ / 4) (by positivity)
    hc (by linarith) (by linarith) hρ hr
  exact DiscControl.of_jets hi hp hu hz hρ' hr'

open Set

/-- Construct a component for Green's formula from smooth interior data,
simple branches and pointwise size estimates near the boundary. -/
def BoundedComponent.of_distance (F : MetricFamily) (z : ℂ) (D : Set ℂ)
    (openD : IsOpen D) (bounded : Bornology.IsBounded D) (boundary : Sliced (frontier D))
    (interior : ∀ w ∈ D, F.Interior z w)
    (smoothU : ∀ w ∈ D, ContDiffAt ℝ ∞ (fun a => F.U (z,a)) w)
    (smoothZ : ∀ w ∈ D, ContDiffAt ℝ ∞ (baseU F.U z) w)
    (control : ∀ x ∈ frontier D, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝[D] x,
      |Real.log (infDist v Dᶜ) + Real.log (F.ρ z v)| ≤ C ∧
      ‖F.r z v‖ ≤ C * infDist v Dᶜ)
    {n : ℕ} (s : Fin n → ℂ → ℂ) (hol : ∀ j, AnalyticAt ℂ (s j) z)
    (inside : ∀ j, s j z ∈ D) (roots : ∀ j, ∀ᶠ t in 𝓝 z, F.p t (s j t) = 0)
    (simple : ∀ j, deriv (F.p z) (s j z) ≠ 0)
    (exhaustive : ∀ w ∈ D, F.p z w = 0 → ∃ j, s j z = w)
    (distinct : Function.Injective (fun j => s j z)) : BoundedComponent z := by
  refine BoundedComponent.of_collars F z D openD bounded boundary interior
    (fun w hw => (smoothZ w hw).of_le (by simp))
    (fun w hw => ((interior w hw).regularBar_smooth (smoothU w hw)
      (smoothZ w hw)).of_le (by simp)) ?_ s hol inside roots simple exhaustive distinct
  intro x hx
  have ho : x ∉ D := by simpa [openD.interior_eq] using hx.2
  have hc := (control x hx).choose_spec
  refine Collar.of_distance openD ho hc.1 ?_
  let a := fun j => s j z
  have hn : x ∉ range a := by
    rintro ⟨j,rfl⟩
    exact ho (inside j)
  filter_upwards [self_mem_nhdsWithin,hc.2,mem_nhdsWithin_of_mem_nhds
    ((finite_range a).isClosed.isOpen_compl.mem_nhds hn)] with v hv h hh
  exact ⟨interior v hv,fun he => hh (exhaustive v hv he),smoothU v hv,smoothZ v hv,h⟩

end MetricFamily
end Levi.ConePencil
