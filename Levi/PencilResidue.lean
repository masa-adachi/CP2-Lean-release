import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exceptional direction of the pencil

Sections 6–7 of *Hyperbolic cone metrics and the Baum–Bott sum on a pencil of lines*.
The local input is the defining form in a regular frame, the regularized metric
derivative and the continuous contribution of all other clusters. We construct
the simple root by the analytic inverse function theorem and compute the pole
in the pencil frame. The metric derivative need only be continuous.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology

/-- One summand of (7). The notation `Uw` denotes a derivative of the regularized
log density, which remains finite at the root. -/
def coeff (Q S Pw Uw : ℂ) : ℂ := (2 * Q * Uw ^ 2 - 2 * S * Uw) / Pw

/-- Reparametrizing a fiber with derivative `a` preserves the summand. -/
theorem coeff_fiber (Q S Pw Uw a : ℂ) (ha : a ≠ 0) :
    coeff Q (S / a) (Pw / a ^ 2) (Uw / a) = coeff Q S Pw Uw := by
  by_cases h : Pw = 0
  · simp [coeff,h]
  unfold coeff
  field_simp
  ring

/-- Under a base coordinate change the summand transforms as a one-form. -/
theorem coeff_base (Q S Pw Uw a : ℂ) :
    coeff (Q / a) (S / a) Pw Uw = coeff Q S Pw Uw / a := by
  simp only [coeff,div_eq_mul_inv]
  ring

/-- Formula (10) at a root, with logarithmic derivative `t = g_w/g`. -/
theorem coeff_frame (Q S Pw Uw g t : ℂ) (hg : g ≠ 0) :
    coeff (g * Q) (g * (S - Q * t)) (g * Pw) (Uw - t/2) =
      coeff Q S Pw Uw + (S*t - Q*t^2/2) / Pw := by
  by_cases h : Pw = 0
  · simp [coeff,h]
  unfold coeff
  field_simp
  ring

/-- A change of frame pulled back from the base leaves the coefficient unchanged. -/
theorem coeff_base_frame (Q S Pw Uw g : ℂ) (hg : g ≠ 0) :
    coeff (g * Q) (g * S) (g * Pw) Uw = coeff Q S Pw Uw := by
  simpa using coeff_frame Q S Pw Uw g 0 hg

/-- The logarithmic derivative of the pencil transition `u ↦ u⁻ⁿ`. -/
theorem pencil_log_deriv (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    deriv (fun w : ℂ => w⁻¹ ^ n) u / u⁻¹ ^ n = -(n : ℂ) / u := by
  rw [((hasDerivAt_inv hu).pow n).deriv]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_succ, inv_pow]
    field_simp
    ring

/-- The coordinates in the source are the base parameter `z` and the fiber
coordinate `u`. The target has affine coordinates `(x,y)` near the center. -/
def blowDown (p : ℂ × ℂ) : ℂ × ℂ := (p.2,p.1 * p.2)

@[simp] theorem blowDown_zero : blowDown 0 = 0 := by simp [blowDown]

/-- The coefficients of the pullback of `A dx + C dy` in the regular frame. -/
def vertical (A C : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  A (blowDown p) + p.1 * C (blowDown p)

def horizontal (C : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  p.2 * C (blowDown p)

/-- The coefficient of `dz ∧ du` in the exterior derivative. -/
def curl (A C : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ (vertical A C) p (1,0) - fderiv ℂ (horizontal C) p (0,1)

def verticalDeriv (A C : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ (vertical A C) p (0,1)

theorem blowDown_analytic (p : ℂ × ℂ) : AnalyticAt ℂ blowDown p :=
  analyticAt_snd.prod (analyticAt_fst.mul analyticAt_snd)

variable {A C : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem vertical_analytic (hA : AnalyticAt ℂ A (blowDown p))
    (hC : AnalyticAt ℂ C (blowDown p)) : AnalyticAt ℂ (vertical A C) p :=
  (hA.comp (blowDown_analytic p)).add (analyticAt_fst.mul (hC.comp (blowDown_analytic p)))

/-- The chain rule for the blow-up in both coordinate directions. -/
theorem blowDown_fderiv (p v : ℂ × ℂ) :
    fderiv ℂ blowDown p v = (v.2, v.1 * p.2 + p.1 * v.2) := by
  have hz := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have hu := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  rw [show fderiv ℂ blowDown p = _ from (hu.prodMk (hz.mul hu)).fderiv]
  simp [ContinuousLinearMap.prod_apply,add_comm,mul_comm]

theorem vertical_fderiv (hA : DifferentiableAt ℂ A (blowDown p))
    (hC : DifferentiableAt ℂ C (blowDown p)) (v : ℂ × ℂ) :
    fderiv ℂ (vertical A C) p v =
      fderiv ℂ A (blowDown p) (fderiv ℂ blowDown p v) +
      (v.1 * C (blowDown p) + p.1 * fderiv ℂ C (blowDown p) (fderiv ℂ blowDown p v)) := by
  have hb := (blowDown_analytic p).differentiableAt.hasFDerivAt
  have h := (hA.hasFDerivAt.comp p hb).add
    (hasFDerivAt_fst.mul (hC.hasFDerivAt.comp p hb))
  rw [show fderiv ℂ (vertical A C) p = _ from h.fderiv]
  simp [add_comm,mul_comm,add_left_comm,add_assoc]

theorem horizontal_fderiv (hC : DifferentiableAt ℂ C (blowDown p)) (v : ℂ × ℂ) :
    fderiv ℂ (horizontal C) p v =
      v.2 * C (blowDown p) + p.2 * fderiv ℂ C (blowDown p) (fderiv ℂ blowDown p v) := by
  have hb := (blowDown_analytic p).differentiableAt.hasFDerivAt
  have h := hasFDerivAt_snd.mul (hC.hasFDerivAt.comp p hb)
  rw [show fderiv ℂ (horizontal C) p = _ from h.fderiv]
  simp [add_comm,mul_comm]

/-- Formula (12). The factor of `u` makes the first term in the frame
correction regular. -/
theorem curl_blowDown (hA : DifferentiableAt ℂ A (blowDown p))
    (hC : DifferentiableAt ℂ C (blowDown p)) :
    curl A C p = p.2 * (fderiv ℂ A (blowDown p) (0,1) - fderiv ℂ C (blowDown p) (1,0)) := by
  rw [curl,vertical_fderiv hA hC,horizontal_fderiv hC,blowDown_fderiv,blowDown_fderiv]
  simp only [one_mul,zero_mul,mul_zero,zero_add,add_zero,mul_one]
  rw [show ((0,p.2) : ℂ × ℂ) = p.2 • ((0,1) : ℂ × ℂ) by simp,
      show ((1,p.1) : ℂ × ℂ) = ((1,0) : ℂ × ℂ) + p.1 • ((0,1) : ℂ × ℂ) by simp,
      map_add]
  simp only [map_smul,smul_eq_mul]
  ring

theorem vertical_fderiv_zero (hA : AnalyticAt ℂ A 0) (hC : AnalyticAt ℂ C 0)
    (v : ℂ × ℂ) :
    fderiv ℂ (vertical A C) 0 v = v.2 * fderiv ℂ A 0 (1,0) + v.1 * C 0 := by
  rw [vertical_fderiv (by simpa using hA.differentiableAt)
    (by simpa using hC.differentiableAt),blowDown_fderiv]
  simp only [blowDown_zero,Prod.fst_zero,Prod.snd_zero,zero_mul,mul_zero,zero_add,add_zero]
  rw [show ((v.2,0) : ℂ × ℂ) = v.2 • ((1,0) : ℂ × ℂ) by simp,map_smul,smul_eq_mul]

/-- A simple fiber root is a locally unique holomorphic branch. -/
theorem simple_branch {P : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ P 0) (h₀ : P 0 = 0)
    (hv : fderiv ℂ P 0 (0,1) ≠ 0) :
    ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ 0 ∧ σ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), P (z,σ z) = 0) ∧
      (∀ᶠ p in 𝓝 (0 : ℂ × ℂ), P p = 0 → p.2 = σ p.1) := by
  let F (p : ℂ × ℂ) := (p.1, P p)
  have hF : AnalyticAt ℂ F 0 := analyticAt_fst.prod h
  have he : F 0 = 0 := Prod.ext rfl h₀
  have hker (v : ℂ × ℂ) (hzero : fderiv ℂ F 0 v = 0) : v = 0 := by
    rw [show fderiv ℂ F 0 = _ from (hasFDerivAt_fst.prodMk h.differentiableAt.hasFDerivAt).fderiv]
      at hzero
    have hv₁ : v.1 = 0 := congrArg Prod.fst hzero
    have hv₂ : fderiv ℂ P 0 v = 0 := congrArg Prod.snd hzero
    have hs : v.2 • ((0,1) : ℂ × ℂ) = v := by apply Prod.ext <;> simp [hv₁]
    rw [← hs,map_smul,smul_eq_mul] at hv₂
    exact Prod.ext hv₁ ((mul_eq_zero.mp hv₂).resolve_right hv)
  have hi : Function.Injective (fderiv ℂ F 0).toLinearMap := by
    intro p q hpq
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr hpq))
  let L := (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt F (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) 0 := hF.hasStrictFDerivAt
  let E := hs.toPartialHomeomorph F
  have hp : 0 ∈ E.source := hs.mem_toPartialHomeomorph_source
  have he' : E 0 = 0 := he
  have ht : 0 ∈ E.target := he' ▸ E.map_source hp
  have hi' : AnalyticAt ℂ (⇑E.symm) (F 0) := E.analyticAt_symm' (i := L) hp hF rfl
  rw [he] at hi'
  have hli : E.symm 0 = 0 := by simpa only [he'] using E.left_inv hp
  have hl : AnalyticAt ℂ (fun z : ℂ => (z,(0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨fun z => (E.symm (z,0)).2,analyticAt_snd.comp (hi'.comp (f := fun z : ℂ => (z,(0 : ℂ))) hl),?_,?_,?_⟩
  · exact congrArg Prod.snd hli
  · filter_upwards [hl.continuousAt.eventually (E.eventually_right_inverse ht)] with z hz
    have hx : (E.symm (z,0)).1 = z := congrArg Prod.fst hz
    have hy : P (E.symm (z,0)) = 0 := congrArg Prod.snd hz
    rwa [show (z,(E.symm (z,0)).2) = E.symm (z,0) from Prod.ext hx.symm rfl]
  · filter_upwards [E.eventually_left_inverse hp] with p hq
    intro hq'
    have hs' : E p = (p.1,0) := Prod.ext rfl hq'
    rw [← hs',hq]

/-- The analytic branch in the regular frame and its first derivative. -/
theorem exceptional_branch (hA : AnalyticAt ℂ A 0) (hC : AnalyticAt ℂ C 0)
    (ha : A 0 = 0) (hw : fderiv ℂ A 0 (1,0) ≠ 0) :
    ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ 0 ∧ σ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), vertical A C (z,σ z) = 0) ∧
      (∀ᶠ p in 𝓝 (0 : ℂ × ℂ), vertical A C p = 0 → p.2 = σ p.1) ∧
      deriv σ 0 = -C 0 / fderiv ℂ A 0 (1,0) := by
  have hp : AnalyticAt ℂ (vertical A C) 0 :=
    vertical_analytic (by simpa using hA) (by simpa using hC)
  have hv : fderiv ℂ (vertical A C) 0 (0,1) ≠ 0 := by
    simpa [vertical_fderiv_zero hA hC] using hw
  obtain ⟨σ,hσ,h₀,hr,hu⟩ := simple_branch hp (by simp [vertical,ha]) hv
  refine ⟨σ,hσ,h₀,hr,hu,?_⟩
  have hd : HasDerivAt (fun z : ℂ => (z,σ z)) (1,deriv σ 0) 0 :=
    (hasDerivAt_id' (0:ℂ)).prodMk hσ.differentiableAt.hasDerivAt
  have hzero := (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (show (0 : ℂ × ℂ) = (0,σ 0) from Prod.ext rfl h₀.symm)).unique
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq hr)
  rw [vertical_fderiv_zero hA hC] at hzero
  simp only [one_mul] at hzero
  exact (eq_div_iff hw).mpr (eq_neg_of_add_eq_zero_left hzero)

/-- The root contribution in the pencil frame, computed from the regular
frame using the unit `u⁻ⁿ`, where `n = d+2`. -/
def pencilTerm (n : ℕ) (A C U : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  let g := p.2⁻¹ ^ n
  let t := deriv (fun u : ℂ => u⁻¹ ^ n) p.2 / g
  coeff (g * horizontal C p) (g * (curl A C p - horizontal C p * t))
    (g * verticalDeriv A C p) (U p - t/2)

/-- Local data at a noninflectional center. The base direction is normalized
to `z = 0`. Here `U` is the regularized *derivative* in the regular frame.
The summation hypothesis is needed only for actual nearby roots off `u = 0`. -/
structure ExceptionalChart (d : ℕ) (B : ℂ → ℂ) where
  A : ℂ × ℂ → ℂ
  C : ℂ × ℂ → ℂ
  U : ℂ × ℂ → ℂ
  others : ℂ → ℂ
  hA : AnalyticAt ℂ A 0
  hC : AnalyticAt ℂ C 0
  tangent : A 0 = 0
  regular : C 0 ≠ 0
  simple : fderiv ℂ A 0 (1,0) ≠ 0
  metric : ContinuousAt U 0
  clusters : ContinuousAt others 0
  assemble : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 → vertical A C p = 0 →
    B p.1 = pencilTerm (d+2) A C U p + others p.1

/-- Separate the regular correction from the singular one along a simple
branch. No division by the horizontal coefficient occurs. -/
theorem pencilTerm_split (n : ℕ) (U : ℂ × ℂ → ℂ)
    (hA : DifferentiableAt ℂ A (blowDown p)) (hC : DifferentiableAt ℂ C (blowDown p))
    (hu : p.2 ≠ 0) (hw : verticalDeriv A C p ≠ 0) :
    pencilTerm n A C U p =
      coeff (horizontal C p) (curl A C p) (verticalDeriv A C p) (U p) -
        n * (fderiv ℂ A (blowDown p) (0,1) - fderiv ℂ C (blowDown p) (1,0)) /
          verticalDeriv A C p -
        (n : ℂ)^2 * C (blowDown p) / (2 * verticalDeriv A C p * p.2) := by
  dsimp only [pencilTerm]
  rw [pencil_log_deriv n hu,coeff_frame _ _ _ _ _ _ (pow_ne_zero _ (inv_ne_zero hu)),
    curl_blowDown hA hC,horizontal]
  rw [sub_sub,sub_eq_add_neg (coeff _ _ _ _),add_right_inj]
  field_simp [hu,hw]
  ring

/-- Divided differences give a continuous remainder, even if the regular
part of the pencil coefficient is only continuous at the center. -/
private theorem pole_expansion {σ c w b N : ℂ → ℂ} {n : ℂ}
    (hσ : AnalyticAt ℂ σ 0) (h₀ : σ 0 = 0)
    (hd : deriv σ 0 = -c 0 / w 0) (hc : DifferentiableAt ℂ c 0) (hc₀ : c 0 ≠ 0)
    (hw : DifferentiableAt ℂ w 0) (hw₀ : w 0 ≠ 0) (hN : ContinuousAt N 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → σ z ≠ 0 →
      b z = N z - n^2 * c z / (2 * w z * σ z)) :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), b z = (n^2/2) / z + R z := by
  let T := dslope σ 0
  have ht₀ : T 0 = -c 0 / w 0 := (dslope_same σ 0).trans hd
  have ht₁ : T 0 ≠ 0 := ht₀.symm ▸ div_ne_zero (neg_ne_zero.mpr hc₀) hw₀
  have ht : DifferentiableAt ℂ T 0 := by
    have hs : {z | AnalyticAt ℂ σ z} ∈ 𝓝 0 := hσ.eventually_analyticAt
    exact ((Complex.differentiableOn_dslope hs).mpr
      (fun _ hz => (show AnalyticAt ℂ σ _ from hz).differentiableAt.differentiableWithinAt)
      ).differentiableAt hs
  let H (z : ℂ) := -(n^2 * c z) / (2 * w z * T z)
  have hh : DifferentiableAt ℂ H 0 :=
    ((hc.const_mul _).neg).div ((hw.const_mul _).mul ht)
      (mul_ne_zero (mul_ne_zero two_ne_zero hw₀) ht₁)
  have hh₀ : H 0 = n^2/2 := by
    unfold H
    rw [ht₀]
    field_simp
    ring
  refine ⟨fun z => N z + dslope H 0 z,hN.add (continuousAt_dslope_same.mpr hh),?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (ht.continuousAt.eventually_ne ht₁).filter_mono nhdsWithin_le_nhds] with z hz hex htz
  have hn : z ≠ 0 := hz
  have hσz : σ z = z * T z := by
    simpa only [h₀,sub_zero,smul_eq_mul,T] using (sub_smul_dslope σ 0 z).symm
  rw [hex hn (hσz.symm ▸ mul_ne_zero hn htz),hσz,dslope_of_ne _ hn,
    slope_def_field,hh₀,sub_zero]
  unfold H
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

namespace ExceptionalChart
variable {d : ℕ} {B : ℂ → ℂ} (E : ExceptionalChart d B)
include E

/-- Formula (13), with a continuous remainder in the normalized chart. -/
theorem expansion :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      B z = (((d : ℂ) + 2)^2/2) / z + R z := by
  obtain ⟨σ,hσ,h₀,hr,_,hd⟩ := exceptional_branch E.hA E.hC E.tangent E.simple
  let q (z : ℂ) := (z,σ z)
  have hq : AnalyticAt ℂ q 0 := analyticAt_id.prod hσ
  have hq₀ : q 0 = 0 := Prod.ext rfl h₀
  let X := blowDown ∘ q
  have hx : AnalyticAt ℂ X 0 := (blowDown_analytic _).comp hq
  have hx₀ : X 0 = 0 := by simp [X,hq₀]
  let c := E.C ∘ X
  let w := verticalDeriv E.A E.C ∘ q
  let t (z : ℂ) := fderiv ℂ E.A (X z) (0,1) - fderiv ℂ E.C (X z) (1,0)
  have hc : AnalyticAt ℂ c 0 := (show AnalyticAt ℂ E.C (X 0) by rw [hx₀]; exact E.hC).comp hx
  have hw : AnalyticAt ℂ w 0 := by
    have hp : AnalyticAt ℂ (vertical E.A E.C) (q 0) :=
      vertical_analytic (by rw [hq₀,blowDown_zero]; exact E.hA)
        (by rw [hq₀,blowDown_zero]; exact E.hC)
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      (hp.fderiv.comp hq)
  have ht : AnalyticAt ℂ t 0 := by
    have hA : AnalyticAt ℂ E.A (X 0) := by rw [hx₀]; exact E.hA
    have hC : AnalyticAt ℂ E.C (X 0) := by rw [hx₀]; exact E.hC
    exact (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      (hA.fderiv.comp hx)).sub
      (((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp (hC.fderiv.comp hx))
  have hc₀ : c 0 = E.C 0 := congrArg E.C hx₀
  have hw₀ : w 0 = fderiv ℂ E.A 0 (1,0) := by
    simp [w,hq₀,verticalDeriv,vertical_fderiv_zero E.hA E.hC]
  have hne : w 0 ≠ 0 := hw₀.symm ▸ E.simple
  have hU : ContinuousAt (E.U ∘ q) 0 :=
    (show ContinuousAt E.U (q 0) by rw [hq₀]; exact E.metric).comp hq.continuousAt
  let N (z : ℂ) := coeff (σ z * c z) (σ z * t z) (w z) (E.U (q z)) -
    ((d:ℂ)+2) * t z / w z + E.others z
  have hN : ContinuousAt N 0 := by
    have hQ := hσ.continuousAt.mul hc.continuousAt
    have hS := hσ.continuousAt.mul ht.continuousAt
    have hr' : ContinuousAt (fun z => coeff (σ z * c z) (σ z * t z) (w z) (E.U (q z))) 0 :=
      ((((continuousAt_const.mul hQ).mul (hU.pow 2)).sub
        ((continuousAt_const.mul hS).mul hU)).div hw.continuousAt hne)
    exact (hr'.sub ((continuousAt_const.mul ht.continuousAt).div hw.continuousAt hne)).add
      E.clusters
  refine pole_expansion hσ h₀ (by rw [hc₀,hw₀,hd]) hc.differentiableAt
    (by rw [hc₀]; exact E.regular) hw.differentiableAt hne hN ?_
  have hq' : Tendsto q (𝓝 0) (𝓝 0) := hq₀ ▸ hq.continuousAt.tendsto
  have hx' : Tendsto X (𝓝 0) (𝓝 0) := hx₀ ▸ hx.continuousAt.tendsto
  filter_upwards [hq'.eventually E.assemble,hr,hw.continuousAt.eventually_ne hne,
    hx'.eventually E.hA.eventually_analyticAt,hx'.eventually E.hC.eventually_analyticAt]
    with z he hz hwz haz hcz
  intro hzne hσne
  have hA : DifferentiableAt ℂ E.A (blowDown (q z)) := haz.differentiableAt
  have hC : DifferentiableAt ℂ E.C (blowDown (q z)) := hcz.differentiableAt
  change B z = _
  rw [show B z = pencilTerm (d+2) E.A E.C E.U (q z) + E.others z from he hzne hσne hz,
    pencilTerm_split (d+2) E.U hA hC hσne hwz,curl_blowDown hA hC,horizontal,
    Nat.cast_add,Nat.cast_ofNat]
  change coeff (σ z * c z) (σ z * t z) (w z) (E.U (q z)) - ((d:ℂ)+2)*t z/w z -
    ((d:ℂ)+2)^2*c z/(2*w z*σ z) + E.others z = _
  unfold N
  ring

/-- The residue is half the square of the degree of the twisting bundle. -/
theorem residue : Tendsto (fun z => z * B z) (𝓝[≠] 0) (𝓝 (((d : ℂ) + 2)^2/2)) := by
  obtain ⟨R,hR,he⟩ := E.expansion
  have hl : Tendsto (fun z : ℂ => z * R z) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using
      (continuousAt_id.mul hR).continuousWithinAt (s := {(0:ℂ)}ᶜ) |>.tendsto
  have h := hl.const_add (((d : ℂ) + 2)^2/2)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [he,self_mem_nhdsWithin] with z hz hn
  rw [hz,mul_add,mul_div_cancel₀ _ (show z ≠ 0 from hn)]

end ExceptionalChart

/-! ## From a homogeneous form to the pencil frame

The hypotheses on the homogeneous coefficients below match the homogeneity
and radial identities of `Levi.CP2.Form`. We work directly in coordinates to
keep this argument independent of the general obstruction. -/

/-- Holomorphic Wirtinger derivative in the vertical variable of a real
regularized log density. -/
def metricDerivative (H : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  ((fderiv ℝ H p (0,1) : ℂ) - Complex.I * (fderiv ℝ H p (0,Complex.I) : ℂ)) / 2

/-- Formula (7) with derivatives evaluated in the current frame. -/
def frameCoeff (P Q : ℂ × ℂ → ℂ) (H : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℂ :=
  coeff (Q p) (fderiv ℂ P p (1,0) - fderiv ℂ Q p (0,1))
    (fderiv ℂ P p (0,1)) (metricDerivative H p)

/-- A local logarithm gives the change of the regularized metric derivative. -/
theorem metricDerivative_frame {H : ℂ × ℂ → ℝ} {g : ℂ × ℂ → ℂ}
    (hh : DifferentiableAt ℝ H p) (hg : DifferentiableAt ℂ g p) (hn : g p ≠ 0) :
    metricDerivative (fun q => H q - Real.log ‖g q‖) p =
      metricDerivative H p - (fderiv ℂ g p (0,1) / g p) / 2 := by
  let L (q : ℂ × ℂ) := Complex.log ((g p)⁻¹ * g q)
  have h₁ : (g p)⁻¹ * g p ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hn]
    exact Complex.one_mem_slitPlane
  have hl : HasFDerivAt L ((g p)⁻¹ • fderiv ℂ g p) p := by
    simpa only [inv_mul_cancel₀ hn,inv_one,one_smul] using
      ((hg.hasFDerivAt.const_mul (g p)⁻¹).clog h₁)
  have he : (fun q => H q - Real.log ‖g q‖) =ᶠ[𝓝 p]
      fun q => H q - (Real.log ‖g p‖ + (L q).re) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with q hq
    unfold L
    rw [Complex.log_re,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero hn))
      (norm_ne_zero_iff.mpr hq),norm_inv,Real.log_inv]
    ring
  have hr := Complex.reCLM.hasFDerivAt.comp p (hl.restrictScalars ℝ)
  have hx (v : ℂ × ℂ) :
      fderiv ℝ (fun q => H q - Real.log ‖g q‖) p v =
        fderiv ℝ H p v - ((g p)⁻¹ * fderiv ℂ g p v).re := by
    rw [he.fderiv_eq]
    exact DFunLike.congr_fun (hh.hasFDerivAt.sub (hr.const_add (Real.log ‖g p‖))).fderiv v
  unfold metricDerivative
  rw [hx,hx,show ((0,Complex.I) : ℂ × ℂ) = Complex.I • ((0,1) : ℂ × ℂ) by simp,
      map_smul (fderiv ℂ g p),smul_eq_mul,mul_left_comm _ Complex.I,Complex.I_mul_re,
      Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_neg]
  have h := Complex.re_add_im ((g p)⁻¹ * fderiv ℂ g p (0,1))
  calc
    _ = metricDerivative H p -
        ((((g p)⁻¹ * fderiv ℂ g p (0,1)).re : ℂ) +
          (((g p)⁻¹ * fderiv ℂ g p (0,1)).im : ℂ) * Complex.I) / 2 := by
          unfold metricDerivative
          rw [show Complex.I • ((0,1) : ℂ × ℂ) = (0,Complex.I) by simp]
          ring
    _ = _ := by
      rw [h,div_eq_mul_inv (fderiv ℂ g p (0,1)),mul_comm (g p)⁻¹,
        show Complex.I • ((0,1) : ℂ × ℂ) = (0,Complex.I) by simp]
      rfl

/-- Product and chain rules give the transformed input of (10) at a root. -/
theorem frameCoeff_unit {P Q g : ℂ × ℂ → ℂ} {H : ℂ × ℂ → ℝ}
    (hp : DifferentiableAt ℂ P p) (hq : DifferentiableAt ℂ Q p)
    (hh : DifferentiableAt ℝ H p) (hg : DifferentiableAt ℂ g p)
    (hn : g p ≠ 0) (hz : P p = 0) :
    frameCoeff (fun q => g q * P q) (fun q => g q * Q q)
      (fun q => H q - Real.log ‖g q‖) p =
    coeff (g p * Q p) (g p * ((fderiv ℂ P p (1,0) - fderiv ℂ Q p (0,1)) -
        Q p * (fderiv ℂ g p (0,1) / g p)))
      (g p * fderiv ℂ P p (0,1)) (metricDerivative H p - (fderiv ℂ g p (0,1) / g p)/2) := by
  unfold frameCoeff
  simp only [metricDerivative_frame hh hg hn,fderiv_mul hg hp,fderiv_mul hg hq,hz,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,zero_mul,add_zero]
  congr 1
  field_simp
  ring

/-- In the fiber coordinate `u`, the affine coefficients are those of
`F₁ dz + F₂ d(1/u)` evaluated at `[1:z:1/u]`. -/
abbrev HomogeneousCoeffs := (Fin 3 → ℂ) → Fin 3 → ℂ

def centerA (F : HomogeneousCoeffs) (x : ℂ × ℂ) : ℂ := F ![x.1,x.2,1] 0
def centerC (F : HomogeneousCoeffs) (x : ℂ × ℂ) : ℂ := F ![x.1,x.2,1] 1
def pencilP (F : HomogeneousCoeffs) (p : ℂ × ℂ) : ℂ := -F ![1,p.1,p.2⁻¹] 2 / p.2^2
def pencilQ (F : HomogeneousCoeffs) (p : ℂ × ℂ) : ℂ := F ![1,p.1,p.2⁻¹] 1

/-- The radial identity supplies the extra inverse power of `u` in the
vertical component. Both coefficients use exactly the same transition. -/
theorem homogeneous_transition {d : ℕ} {F : HomogeneousCoeffs}
    (hom : ∀ (c : ℂ) v j, F (c • v) j = c ^ (d+1) * F v j)
    (radial : ∀ v, ∑ j, F v j * v j = 0) (hu : p.2 ≠ 0) :
    pencilP F p = p.2⁻¹ ^ (d+2) * vertical (centerA F) (centerC F) p ∧
    pencilQ F p = p.2⁻¹ ^ (d+2) * horizontal (centerC F) p := by
  let v : Fin 3 → ℂ := ![p.2,p.1*p.2,1]
  have he : ![1,p.1,p.2⁻¹] = p.2⁻¹ • v := by
    funext i
    match i with
    | 0 => exact (inv_mul_cancel₀ hu).symm
    | 1 =>
      change p.1 = p.2⁻¹ * (p.1 * p.2)
      rw [mul_left_comm,inv_mul_cancel₀ hu,mul_one]
    | 2 => exact (mul_one _).symm
  have hr : F v 0 * p.2 + F v 1 * (p.1*p.2) + F v 2 * 1 = 0 := by
    simpa only [Fin.sum_univ_three] using radial v
  rw [mul_one] at hr
  have hr' : F v 2 = -(F v 0 * p.2 + F v 1 * (p.1*p.2)) :=
    eq_neg_of_add_eq_zero_right hr
  rw [pencilP,pencilQ,he,hom,hom,hr',pow_succ _ (d+1)]
  change -(p.2⁻¹ ^ (d+1) * -(F v 0 * p.2 + F v 1 * (p.1*p.2))) / p.2^2 =
    p.2⁻¹ ^ (d+1) * p.2⁻¹ * (F v 0 + p.1 * F v 1) ∧
    p.2⁻¹ ^ (d+1) * F v 1 = p.2⁻¹ ^ (d+1) * p.2⁻¹ * (p.2 * F v 1)
  constructor
  · field_simp
    ring
  · rw [mul_assoc,← mul_assoc p.2⁻¹,inv_mul_cancel₀ hu,one_mul]


/-- The summand computed from the actual affine components, including the
metric correction, agrees with the expression used in the residue calculation. -/
theorem homogeneous_pencilTerm {d : ℕ} {F : HomogeneousCoeffs} {H : ℂ × ℂ → ℝ}
    (hom : ∀ (c : ℂ) v j, F (c • v) j = c ^ (d+1) * F v j)
    (radial : ∀ v, ∑ j, F v j * v j = 0)
    (hA : AnalyticAt ℂ (centerA F) (blowDown p))
    (hC : AnalyticAt ℂ (centerC F) (blowDown p))
    (hh : DifferentiableAt ℝ H p) (hu : p.2 ≠ 0)
    (hz : vertical (centerA F) (centerC F) p = 0) :
    frameCoeff (pencilP F) (pencilQ F) (fun q => H q - Real.log ‖q.2⁻¹ ^ (d+2)‖) p =
      pencilTerm (d+2) (centerA F) (centerC F) (metricDerivative H) p := by
  let g (q : ℂ × ℂ) := q.2⁻¹ ^ (d+2)
  have hd := (hasDerivAt_inv hu).pow (d+2)
  have hg : DifferentiableAt ℂ g p :=
    (hd.comp_hasFDerivAt p hasFDerivAt_snd).differentiableAt
  have hg' : fderiv ℂ g p (0,1) = deriv (fun u : ℂ => u⁻¹ ^ (d+2)) p.2 := by
    rw [show fderiv ℂ g p = _ from (hd.comp_hasFDerivAt p hasFDerivAt_snd).fderiv,hd.deriv]
    simp
  have hp := (vertical_analytic hA hC).differentiableAt
  have hq : DifferentiableAt ℂ (horizontal (centerC F)) p :=
    differentiableAt_snd.mul (hC.comp (blowDown_analytic p)).differentiableAt
  have he := (continuousAt_snd.eventually_ne hu).mono fun q hq' =>
    homogeneous_transition (p := q) hom radial hq'
  have heP : pencilP F =ᶠ[𝓝 p] (fun q => g q * vertical (centerA F) (centerC F) q) :=
    he.mono fun _ h => h.1
  have heQ : pencilQ F =ᶠ[𝓝 p] (fun q => g q * horizontal (centerC F) q) :=
    he.mono fun _ h => h.2
  refine Eq.trans ?_ ((frameCoeff_unit hp hq hh hg (pow_ne_zero _ (inv_ne_zero hu)) hz).trans ?_)
  · unfold frameCoeff
    rw [heP.fderiv_eq,heQ.fderiv_eq,heQ.self_of_nhds]
  · rw [hg']
    rfl

/-- Construct the local chart from a homogeneous defining form. The analytic
input for the metric is a real `C¹` function regularized in the center frame.
Only the other clusters and the identification of their sum with `B` remain
as data concerning the rest of the fiber. -/
def ExceptionalChart.ofHomogeneous {d : ℕ} {B : ℂ → ℂ} {F : HomogeneousCoeffs}
    (hom : ∀ (c : ℂ) v j, F (c • v) j = c ^ (d+1) * F v j)
    (radial : ∀ v, ∑ j, F v j * v j = 0)
    (hol : ∀ (j : Fin 3) v, AnalyticAt ℂ (fun x => F x j) v)
    (ha : centerA F 0 = 0) (hc : centerC F 0 ≠ 0)
    (hw : fderiv ℂ (centerA F) 0 (1,0) ≠ 0)
    (H : ℂ × ℂ → ℝ) (hH : ContDiffAt ℝ 1 H 0)
    (others : ℂ → ℂ) (ho : ContinuousAt others 0)
    (he : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 → pencilP F p = 0 →
      B p.1 = frameCoeff (pencilP F) (pencilQ F)
        (fun q => H q - Real.log ‖q.2⁻¹ ^ (d+2)‖) p + others p.1) :
    ExceptionalChart d B := by
  have hrep : ∀ x : ℂ × ℂ, AnalyticAt ℂ (fun y : ℂ × ℂ => ![y.1,y.2,(1:ℂ)]) x := by
    intro x
    refine AnalyticAt.pi (f := fun j (y : ℂ × ℂ) => ![y.1,y.2,(1:ℂ)] j) ?_
    intro j
    match j with
    | 0 => exact analyticAt_fst
    | 1 => exact analyticAt_snd
    | 2 => exact analyticAt_const
  have hA (x : ℂ × ℂ) : AnalyticAt ℂ (centerA F) x := (hol 0 _).comp (hrep x)
  have hC (x : ℂ × ℂ) : AnalyticAt ℂ (centerC F) x := (hol 1 _).comp (hrep x)
  refine ⟨centerA F,centerC F,metricDerivative H,others,hA _,hC _,ha,hc,hw,?_,ho,?_⟩
  · have hd : ContDiffAt ℝ 0 (fderiv ℝ H) 0 := hH.fderiv_right (by simp)
    have hd' (v : ℂ × ℂ) : ContinuousAt (fun q => (fderiv ℝ H q v : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt).comp hd.continuousAt)
    exact ((hd' (0,1)).sub ((hd' (0,Complex.I)).const_mul _)).div_const _
  · filter_upwards [he,hH.eventually (by simp)] with p hp hh
    intro hz hu hr
    have hv : pencilP F p = 0 := by
      rw [(homogeneous_transition hom radial hu).1,hr,mul_zero]
    rw [hp hz hu hv,homogeneous_pencilTerm hom radial (hA _) (hC _) (hh.differentiableAt le_rfl)
      hu hr]

end Levi.ConePencil
