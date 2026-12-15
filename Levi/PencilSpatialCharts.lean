import Levi.PencilSpatialRegular

/-!
# Scalar limits in fixed omitted-point coordinates

The chosen omitted points may change discontinuously from fiber to
fiber. A change between two fixed frames is independent of the parameter.
The logarithm of its unit drops out of every parameter quotient, so the
scalar limits on the chosen sides imply joint regularity in every chart.
-/

noncomputable section
namespace Levi.ConePencil
open Complex Set Filter Topology Levi.Transverse Levi.CP2
open scoped ContDiff

/-- Transport the parameter problem and all its subsequences by a continuous
spatial map and a parameter-independent change of the potential. -/
def MovingLimits.pullback {U V : ℂ → ℂ → ℝ} {z w e : ℂ} {f : ℂ → ℂ} {c : ℂ → ℝ}
    (H : MovingLimits V (z,f w) e) (hf : ContinuousAt f w)
    (he : ∀ᶠ y in 𝓝 w, ∀ t, U t y = V t (f y) - c y) : MovingLimits U (z,w) e where
  base :=
    { domain := H.base.domain
      isOpen := H.base.isOpen
      bounded := H.base.bounded
      coeff := H.base.coeff
      source := H.base.source
      nonneg := H.base.nonneg
      readout := H.base.readout
      local_eq := H.base.local_eq
      extract := by
        intro p hp
        obtain ⟨σ,u,hσ,hu,ht⟩ := H.base.extract p hp
        refine ⟨σ,u,hσ,hu,ht.congr ?_⟩
        intro n
        simp only [paramQuot,he.self_of_nhds,sub_sub_sub_cancel_right] }
  extract p hp := by
    let q := fun n => (((p n).1.1,f (p n).1.2),(p n).2)
    have hq : Tendsto q atTop (𝓝 (z,f w) ×ˢ 𝓝[≠] (0:ℝ)) :=
      (hp.fst.fst_nhds.prodMk_nhds (hf.tendsto.comp hp.fst.snd_nhds)).prodMk hp.snd
    obtain ⟨σ,u,hσ,hu,ht⟩ := H.extract q hq
    refine ⟨σ,u,hσ,hu,ht.congr' ?_⟩
    filter_upwards [(hp.fst.snd_nhds.comp hσ.tendsto_atTop).eventually he] with n hn
    simp only [q,fiberQuot,paramQuot,Function.comp_apply] at hn ⊢
    rw [hn,hn,sub_sub_sub_cancel_right]

namespace SolvedPencil
variable {d : ℕ} {F : Form d} {M : Set P} {t s a b : ℂ}
variable (S : SolvedPencil F M)

open private choose_chart factor from Levi.PencilContinueEquation

/-- A single scalar limit hypothesis on the domains actually used in the
construction. The two spatial directions do not need separate estimates. -/
def ScalarLimits : Prop :=
  ∀ z, ∀ hz : z ∉ badParameters F M, ∀ i, ∀ w ∈ (S z hz).domains.D i,
    ∀ e ∈ ({1,I} : Set ℂ), Nonempty
      (MovingLimits (Function.curry (S.localU ((S z hz).domains.a i))) (z,w) e)

/-- This identity also holds on bad fibers, with the specified extension of U. -/
theorem local_change_fixed (a b : ℂ) (hn : 1 + (a-b)*s ≠ 0) (t : ℂ) :
    S.localU a (t,s) = S.localU b (t,s / (1 + (a-b)*s)) -
      Real.log ‖(1 + (a-b)*s)^(d+2)‖ := by
  by_cases hs : s = 0
  · subst s
    simp [localU]
  have hi : (s / (1 + (a-b)*s))⁻¹ + b = s⁻¹ + a := by
    rw [inv_div,div_eq_mul_inv,← factor a hs,sub_add_cancel]
  have hu : flipUnit d b (s⁻¹+a) = (1+(a-b)*s)^(d+2) * flipUnit d a (s⁻¹+a) := by
    rw [flipUnit,flipUnit,factor a hs,mul_pow,add_sub_cancel_right]
  have hu' : flipUnit d a (s⁻¹+a) ≠ 0 := by simp [flipUnit,hs]
  simp only [localU,hs,div_ne_zero hs hn,if_false,hi]
  rw [hu,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hn))
    (norm_ne_zero_iff.mpr hu')]
  ring

theorem local_limits (a : ℂ) (ht : t ∉ badParameters F M) (hm : omittedPoint t a s ∉ M)
    (h : S.ScalarLimits) : ∀ e ∈ ({1,I} : Set ℂ),
      Nonempty (MovingLimits (Function.curry (S.localU a)) (t,s) e) := by
  intro e he
  obtain ⟨i,hn,hi⟩ := choose_chart S a ht hm
  let b := (S t ht).domains.a i
  let u := fun y => 1 + (a-b)*y
  let f := fun y => y / u y
  have hu : ContinuousAt u s := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hf : ContinuousAt f s := continuousAt_id.div hu hn
  obtain ⟨H⟩ := h t ht i _ hi e he
  refine ⟨MovingLimits.pullback (f := f) (c := fun y => Real.log ‖u y^(d+2)‖) H hf ?_⟩
  filter_upwards [hu.eventually_ne hn] with y hy z
  exact S.local_change_fixed a b hy z

/-- Joint C¹ regularity in every fixed omitted-point coordinate. -/
theorem local_C1 (a : ℂ) (hM : IsClosed M) (ht : t ∉ badParameters F M)
    (hm : omittedPoint t a s ∉ M) (hk : IsClosed (badParameters F M))
    (h : S.ScalarLimits) : ContDiffAt ℝ 1 (S.localU a) (t,s) := by
  apply S.local_C1_of_moving a hM ht hm hk
  filter_upwards [regular_chart a hM ht hm hk] with x hx
  exact S.local_limits a hx.1 hx.2 h

theorem affine_C1 (hM : IsClosed M) (ht : t ∉ badParameters F M)
    (hm : affinePoint (t,s) ∉ M) (hk : IsClosed (badParameters F M))
    (h : S.ScalarLimits) : ContDiffAt ℝ 1 S.U (t,s) := by
  let a := s + 1
  have hn : s ≠ a := by simp [a]
  have hm' : omittedPoint t a (flipCoord a s) ∉ M := by
    rw [flipCoord,omittedPoint_eq t hn]
    exact hm
  have hf₀ : ContDiffAt ℝ 1 (flipCoord a) s := (flipCoord_hol hn).contDiffAt.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 1 (fun p : ℂ × ℂ => (p.1,flipCoord a p.2)) (t,s) :=
    contDiffAt_fst.prodMk (hf₀.comp (g := flipCoord a) (f := Prod.snd)
      (t,s) contDiffAt_snd)
  have hu : AnalyticAt ℂ (flipUnit d a) s := (analyticAt_id.sub analyticAt_const).pow _
  have hu' : flipUnit d a s ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hn)
  have hl : ContDiffAt ℝ 1 (fun w => Real.log ‖flipUnit d a w‖) s :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hu').log (norm_ne_zero_iff.mpr hu')
  apply (((S.local_C1 a hM ht hm' hk h).comp (t,s) hf).sub
    (hl.comp (t,s) contDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt (@Prod.snd ℂ ℂ) (t,s) from continuousAt_snd).eventually_ne hn]
    with x hx
  exact (S.localU_pull (t := x.1) a hx).eq_of_nhds

end SolvedPencil
end Levi.ConePencil
