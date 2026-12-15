import Levi.PencilIteration
import Mathlib.Analysis.Calculus.DSlope

/-!
# Secant equations for the moving-parameter quotients

The equation for the difference has a nonnegative zeroth-order term.
Its forcing only differentiates the prescribed coefficient, so obtaining
a bound does not require a parameter derivative of the unknown solution.
On a collar the coefficient is constant and the forcing vanishes.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.Transverse Filter Topology Asymptotics
open scoped ContDiff
open private lap_scaled from Levi.PencilIteration

variable {U : ℂ → ℂ → ℝ} {a : ℂ × ℂ → ℝ} {z x e : ℂ} {p : ℂ × ℝ}

private theorem secant_eq {a₀ a₁ : ℝ} (h₀ : ContDiffAt ℝ ∞ (U p.1) x)
    (h₁ : ContDiffAt ℝ ∞ (U (p.1 + p.2 • e)) x)
    (he₀ : planarLap (U p.1) x = a₀ * Real.exp (2 * U p.1 x))
    (he₁ : planarLap (U (p.1 + p.2 • e)) x = a₁ * Real.exp (2 * U (p.1 + p.2 • e) x)) :
    planarLap (fiberQuot U e p) x -
      liouvilleSecant a₀ (U p.1 x) (U (p.1 + p.2 • e) x) * fiberQuot U e p x =
      (p.2⁻¹ * (a₁-a₀)) * Real.exp (2 * U (p.1 + p.2 • e) x) := by
  unfold fiberQuot paramQuot
  rw [lap_scaled (h₁.sub h₀),planarLap_sub h₁ h₀,he₁,he₀,
    mul_left_comm (liouvilleSecant _ _ _) _ _,liouvilleSecant_mul]
  ring

/-- The homogeneous secant equation holds without any bound on the size
of the solutions, even close to the outer boundary of a collar. -/
theorem secant_collar (h₀ : ContDiffAt ℝ ∞ (U p.1) x)
    (h₁ : ContDiffAt ℝ ∞ (U (p.1 + p.2 • e)) x)
    (he₀ : planarLap (U p.1) x = 4 * Real.exp (2 * U p.1 x))
    (he₁ : planarLap (U (p.1 + p.2 • e)) x = 4 * Real.exp (2 * U (p.1 + p.2 • e) x)) :
    ContDiffAt ℝ ∞ (fiberQuot U e p) x ∧
      ∃ c : ℝ, 0 ≤ c ∧ planarLap (fiberQuot U e p) x = c * fiberQuot U e p x := by
  refine ⟨contDiffAt_const.mul (h₁.sub h₀),_,liouvilleSecant_nonneg (a := 4) (by norm_num)
    (U p.1 x) (U (p.1 + p.2 • e) x),sub_eq_zero.mp ?_⟩
  rw [secant_eq h₀ h₁ he₀ he₁,sub_self,mul_zero,zero_mul]

private theorem secant_repr (a u v : ℝ) :
    liouvilleSecant a u v =
      2 * a * Real.exp (2*u) * dslope Real.exp 0 (2*v - 2*u) := by
  by_cases h : u = v
  · subst v
    simp [liouvilleSecant,dslope_same,Real.deriv_exp]
  have hh : 2*v - 2*u ≠ 0 := by intro he; apply h; linarith
  rw [liouvilleSecant,if_neg h,dslope_of_ne _ hh,slope_def_field,sub_zero,
    Real.exp_zero,Real.exp_sub,← mul_sub]
  field_simp [sub_ne_zero.mpr (Ne.symm h),Real.exp_ne_zero]
  ring

/-- Continuity of the secant across the diagonal. -/
theorem tendsto_liouvilleSecant {ι : Type*} {l : Filter ι} {A u v : ι → ℝ} {b t : ℝ}
    (hA : Tendsto A l (𝓝 b)) (hu : Tendsto u l (𝓝 t)) (hv : Tendsto v l (𝓝 t)) :
    Tendsto (fun i => liouvilleSecant (A i) (u i) (v i)) l (𝓝 (2 * b * Real.exp (2*t))) := by
  have hh : Tendsto (fun i => 2*v i - 2*u i) l (𝓝 0) := by
    simpa only [sub_self] using (hv.const_mul 2).sub (hu.const_mul 2)
  have hd : Tendsto (dslope Real.exp 0) (𝓝 0) (𝓝 1) := by
    simpa [dslope_same,Real.deriv_exp] using
      (continuousAt_dslope_same.mpr (show DifferentiableAt ℝ Real.exp 0 from Real.differentiableAt_exp)).tendsto
  simp_rw [secant_repr]
  simpa only [mul_one,Function.comp_apply] using
    (((hA.const_mul 2).mul (hu.const_mul 2).rexp).mul (hd.comp hh))

namespace Secant

private abbrev Pair := (ℂ × ℝ) × ℂ

private def left (p : Pair) : ℂ × ℂ := (p.1.1,p.2)
private def right (e : ℂ) (p : Pair) : ℂ × ℂ := (p.1.1 + p.1.2 • e,p.2)

private theorem left_lim :
    Tendsto left (paramFilter z ×ˢ 𝓝 x) (𝓝 (z,x)) :=
  (tendsto_fst.comp tendsto_fst).prodMk_nhds tendsto_snd

private theorem right_lim (e : ℂ) :
    Tendsto (right e) (paramFilter z ×ˢ 𝓝 x) (𝓝 (z,x)) := by
  have hz : Tendsto (fun p : Pair => p.1.1) (paramFilter z ×ˢ 𝓝 x) (𝓝 z) :=
    tendsto_fst.comp tendsto_fst
  have hh : Tendsto (fun p : Pair => p.1.2) (paramFilter z ×ˢ 𝓝 x) (𝓝 (0:ℝ)) :=
    (tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun p : Pair => p.1.1 + p.1.2 • e) (paramFilter z ×ˢ 𝓝 x) (𝓝 z) := by
    simpa using hz.add (hh.smul_const e)
  exact ht.prodMk_nhds tendsto_snd

private theorem coeff_lim (e : ℂ) (ha : ContDiffAt ℝ ∞ a (z,x)) :
    Tendsto (fun p : Pair => p.1.2⁻¹ * (a (right e p) - a (left p)))
      (paramFilter z ×ˢ 𝓝 x) (𝓝 (fderiv ℝ a (z,x) (e,0))) := by
  let l := paramFilter z ×ˢ 𝓝 x
  let r := fun p : Pair => p.1.2
  have hr : Tendsto r l (𝓝[≠] (0:ℝ)) := tendsto_snd.comp tendsto_fst
  have hxy : Tendsto (fun i => (right e i,left i)) l (𝓝 ((z,x),(z,x))) :=
    (right_lim e).prodMk_nhds left_lim
  have hd := ha.hasStrictFDerivAt (by simp)
  have hsub (i : Pair) : right e i - left i = r i • (e,(0:ℂ)) := by
    ext <;> simp [right,left,r]
  have ho : (fun i => right e i - left i) =O[l] r := by
    apply IsBigO.of_bound ‖(e,(0:ℂ))‖
    filter_upwards with i
    rw [hsub,norm_smul,mul_comm]
  have ht := ((hd.isLittleO.comp_tendsto hxy).trans_isBigO ho).tendsto_inv_smul_nhds_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε,hr.eventually self_mem_nhdsWithin] with i hi hi0
  change r i ≠ 0 at hi0
  change dist ((r i)⁻¹ • (a (right e i) - a (left i) -
    fderiv ℝ a (z,x) (right e i - left i))) 0 < ε at hi
  rw [dist_zero_right,hsub,map_smul,smul_sub,inv_smul_smul₀ hi0] at hi
  rw [dist_eq_norm]
  exact hi


private def coeff (U : ℂ → ℂ → ℝ) (a : ℂ × ℂ → ℝ) (e : ℂ) (p : Pair) : ℝ :=
  liouvilleSecant (a (left p)) (Function.uncurry U (left p)) (Function.uncurry U (right e p))

private def source (U : ℂ → ℂ → ℝ) (a : ℂ × ℂ → ℝ) (e : ℂ) (p : Pair) : ℝ :=
  (p.1.2⁻¹ * (a (right e p) - a (left p))) * Real.exp (2 * Function.uncurry U (right e p))

private theorem source_lim (e : ℂ) (hu : ContinuousAt (Function.uncurry U) (z,x))
    (ha : ContDiffAt ℝ ∞ a (z,x)) :
    Tendsto (source U a e) (paramFilter z ×ˢ 𝓝 x)
      (𝓝 (fderiv ℝ a (z,x) (e,0) * Real.exp (2 * U z x))) :=
  (coeff_lim e ha).mul ((hu.tendsto.comp (right_lim e)).const_mul 2).rexp

private theorem near (e : ℂ) (hr : ∀ᶠ p in 𝓝 (z,x), 0 ≤ a p ∧
    ContDiffAt ℝ ∞ (U p.1) p.2 ∧ planarLap (U p.1) p.2 = a p * Real.exp (2 * U p.1 p.2)) :
    ∀ᶠ p in paramFilter z ×ˢ 𝓝 x,
      ContDiffAt ℝ ∞ (fiberQuot U e p.1) p.2 ∧ 0 ≤ coeff U a e p ∧
      planarLap (fiberQuot U e p.1) p.2 - coeff U a e p * fiberQuot U e p.1 p.2 =
        source U a e p := by
  filter_upwards [left_lim.eventually hr,(right_lim e).eventually hr] with p hp hq
  exact ⟨contDiffAt_const.mul (hq.2.1.sub hp.2.1),liouvilleSecant_nonneg hp.1 _ _,
    secant_eq (p := p.1) (e := e) hp.2.1 hq.2.1 hp.2.2 hq.2.2⟩

end Secant

open Secant

/-- Uniform control of the inhomogeneous term on a core neighborhood.
No estimate on the quotient itself is used. -/
theorem secant_core (e : ℂ) (hu : ContinuousAt (Function.uncurry U) (z,x))
    (ha : ContDiffAt ℝ ∞ a (z,x))
    (hr : ∀ᶠ p in 𝓝 (z,x), 0 ≤ a p ∧ ContDiffAt ℝ ∞ (U p.1) p.2 ∧
      planarLap (U p.1) p.2 = a p * Real.exp (2 * U p.1 p.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in paramFilter z ×ˢ 𝓝 x,
      ContDiffAt ℝ ∞ (fiberQuot U e p.1) p.2 ∧
      ∃ c : ℝ, 0 ≤ c ∧ |planarLap (fiberQuot U e p.1) p.2 - c * fiberQuot U e p.1 p.2| ≤ B := by
  let g := fderiv ℝ a (z,x) (e,0) * Real.exp (2 * U z x)
  refine ⟨|g|+1,by positivity,?_⟩
  filter_upwards [near e hr,(source_lim e hu ha).abs.eventually (gt_mem_nhds (lt_add_one |g|))]
    with p hp hg
  refine ⟨hp.1,coeff U a e p,hp.2.1,?_⟩
  rw [hp.2.2]
  exact le_of_lt hg

/-- The linearized residual converges at moving spatial points. A bound
on the quotient suffices for replacing the secant coefficient by the
coefficient on the reference fiber. -/
theorem secant_residual (e : ℂ) (hu : ContinuousAt (Function.uncurry U) (z,x))
    (ha : ContDiffAt ℝ ∞ a (z,x))
    (hr : ∀ᶠ p in 𝓝 (z,x), 0 ≤ a p ∧ ContDiffAt ℝ ∞ (U p.1) p.2 ∧
      planarLap (U p.1) p.2 = a p * Real.exp (2 * U p.1 p.2))
    (hb : ∃ B : ℝ, ∀ᶠ p in paramFilter z ×ˢ 𝓝 x, |fiberQuot U e p.1 p.2| ≤ B) :
    Tendsto (fun p : (ℂ × ℝ) × ℂ => planarLap (fiberQuot U e p.1) p.2 -
      2 * a (z,p.2) * Real.exp (2 * U z p.2) * fiberQuot U e p.1 p.2)
      (paramFilter z ×ˢ 𝓝 x) (𝓝 (fderiv ℝ a (z,x) (e,0) * Real.exp (2 * U z x))) := by
  let l := paramFilter z ×ˢ 𝓝 x
  let c := fun p : Pair => 2 * a (z,p.2) * Real.exp (2 * U z p.2)
  have ht : Tendsto (fun p : Pair => (z,p.2)) l (𝓝 (z,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have hc : Tendsto c l (𝓝 (2 * a (z,x) * Real.exp (2 * U z x))) :=
    ((ha.continuousAt.tendsto.comp ht).const_mul 2).mul ((hu.tendsto.comp ht).const_mul 2).rexp
  have hs : Tendsto (coeff U a e) l (𝓝 (2 * a (z,x) * Real.exp (2 * U z x))) :=
    tendsto_liouvilleSecant (ha.continuousAt.tendsto.comp left_lim) (hu.tendsto.comp left_lim)
      (hu.tendsto.comp (right_lim e))
  have hd : Tendsto (fun p => coeff U a e p - c p) l (𝓝 0) := by
    simpa only [sub_self] using hs.sub hc
  have hq : Tendsto (fun p => (coeff U a e p - c p) * fiberQuot U e p.1 p.2) l (𝓝 0) := by
    apply hd.zero_mul_isBoundedUnder_le
    obtain ⟨B,hB⟩ := hb
    exact ⟨B,by simpa only [eventually_map,Function.comp_apply,Real.norm_eq_abs] using hB⟩
  have hf := (source_lim e hu ha).add hq
  rw [add_zero] at hf
  apply hf.congr'
  filter_upwards [near e hr] with p hp
  rw [← hp.2.2]
  unfold c
  ring

end Levi.ConePencil
