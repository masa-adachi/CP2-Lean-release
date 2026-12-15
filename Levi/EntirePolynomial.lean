import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entire homogeneous functions on the cone

We interpolate one variable at a time. Taking a divided difference lowers
the order of growth at infinity, preserves the polynomial dependence on
parameters at all other interpolation nodes, and preserves holomorphy by
removing the singularity at the node. Liouville gives the base case.
-/

noncomputable section
namespace Levi.EntirePolynomial
open Filter Topology MvPolynomial

private theorem inv_at_infinity : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private theorem lower_order (n : ℕ) (f : ℂ → ℂ) (a : ℂ)
    (h : Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * f z) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z : ℂ => z⁻¹ ^ n * dslope f a z) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => 1 - z⁻¹ * a) (cocompact ℂ) (𝓝 1) := by
    simpa using (inv_at_infinity.mul_const a).const_sub 1
  have hu : Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * f a) (cocompact ℂ) (𝓝 0) := by
    simpa using (inv_at_infinity.pow (n+1)).mul_const (f a)
  have hv := (h.sub hu).mul (ht.inv₀ one_ne_zero)
  rw [sub_zero, zero_mul] at hv
  refine Tendsto.congr' ?_ hv
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := a)).compl_mem_cocompact] with z hz hz'
  change z ≠ 0 at hz
  change z ≠ a at hz'
  have h1 : 1 - z⁻¹ * a = (z - a) / z := by field_simp
  rw [dslope_of_ne _ hz', slope_def_field, h1, pow_succ, inv_div]
  field_simp [sub_ne_zero.mpr hz']
  ring

private theorem interpolate {ι : Type*} (i : ι)
    (n : ℕ) (f : (ι → ℂ) → ℂ → ℂ) (hf : ∀ v, Differentiable ℂ (f v))
    (growth : ∀ v, Tendsto (fun z : ℂ => z⁻¹ ^ n * f v z) (cocompact ℂ) (𝓝 0))
    (nodes : ∀ᶠ a in cocompact ℂ, ∃ P : MvPolynomial ι ℂ, ∀ v, eval v P = f v a) :
    ∃ P : MvPolynomial ι ℂ, ∀ v, eval v P = f v (v i) := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,fun v => ?_⟩
    rw [map_zero]
    exact ((hf v).apply_eq_of_tendsto_cocompact _ (by simpa using growth v)).symm
  | succ n ih =>
    obtain ⟨a,P,hP⟩ := nodes.exists
    let g := fun v => dslope (f v) a
    have hg (v) : Differentiable ℂ (g v) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
        (hf v).differentiableOn)
    have hn : ∀ᶠ b in cocompact ℂ, ∃ Q : MvPolynomial ι ℂ, ∀ v, eval v Q = g v b := by
      filter_upwards [nodes, (isCompact_singleton (x := a)).compl_mem_cocompact] with b hb hne
      obtain ⟨B,hB⟩ := hb
      change b ≠ a at hne
      refine ⟨(B - P) * C (b-a)⁻¹, fun v => ?_⟩
      simp only [map_mul, map_sub, hP, hB, eval_C, g, dslope_of_ne _ hne, slope_def_field,
        div_eq_mul_inv]
    obtain ⟨Q,hQ⟩ := ih g hg (fun v => lower_order n (f v) a (growth v)) hn
    refine ⟨(X i - C a) * Q + P,fun v => ?_⟩
    simp only [map_add, map_mul, map_sub, eval_X, eval_C, hQ, hP, g]
    rw [← smul_eq_mul, sub_smul_dslope, sub_add_cancel]

section Homogeneous
variable {ι : Type*} [Fintype ι] {d : ℕ} (F : (ι → ℂ) → ℂ)
  (hf : Differentiable ℂ F) (hom : ∀ (c : ℂ) v, F (c • v) = c ^ d * F v)

include hf hom in
theorem along_line (x y : ι → ℂ) :
    Tendsto (fun z : ℂ => z⁻¹ ^ (d+1) * F (z • y + x)) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => y + z⁻¹ • x) (cocompact ℂ) (𝓝 y) := by
    simpa using (inv_at_infinity.smul (tendsto_const_nhds (x := x))).const_add y
  have hv := inv_at_infinity.mul (hf.continuous.continuousAt.tendsto.comp ht)
  rw [zero_mul] at hv
  refine Tendsto.congr' ?_ hv
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  change z ≠ 0 at hz
  have h : z⁻¹ • (z • y + x) = y + z⁻¹ • x := by rw [smul_add, inv_smul_smul₀ hz]
  dsimp only [Function.comp_apply]
  rw [← h, hom, pow_succ']
  ring

include hf hom in
/-- Entire homogeneous functions on a finite product of copies of ℂ are
polynomials, without assuming joint analyticity or any implication of a
projective nonexistence theorem. -/
theorem exists_eval : ∃ P : MvPolynomial ι ℂ, ∀ v, eval v P = F v := by
  classical
  have aux (s : Finset ι) (x : ι → ℂ) :
      ∃ P : MvPolynomial ι ℂ, ∀ v, eval v P = F (fun j => if j ∈ s then v j else x j) := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact ⟨C (F x),fun v => by simp⟩
    | @insert i s hi ih =>
      let y : ι → ℂ := Pi.single i 1
      let u (v : ι → ℂ) : ι → ℂ := fun j => if j ∈ s then v j else Function.update x i 0 j
      let f (v : ι → ℂ) (z : ℂ) := F (z • y + u v)
      have hd (v) : Differentiable ℂ (f v) :=
        hf.comp ((differentiable_id.smul_const y).add_const (u v))
      have hn (a : ℂ) : ∃ P : MvPolynomial ι ℂ, ∀ v, eval v P = f v a := by
        obtain ⟨P,hP⟩ := ih (Function.update x i a)
        refine ⟨P, fun v => ?_⟩
        rw [hP]
        apply congrArg F
        funext j
        by_cases hj : j = i
        · subst j
          simp [hi,u,y]
        · simp [y,u,Pi.single_apply,hj]
      obtain ⟨P,hP⟩ := interpolate i (d+1) f hd (fun v => along_line F hf hom (u v) y)
        (Eventually.of_forall hn)
      refine ⟨P, fun v => ?_⟩
      rw [hP]
      apply congrArg F
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi,u,y]
      · simp [y,u,Pi.single_apply,hj]
  simpa using aux Finset.univ 0

theorem eval_analyticAt (P : MvPolynomial ι ℂ) (v : ι → ℂ) :
    AnalyticAt ℂ (fun x => eval x P) v := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt v)

include hf hom in
theorem analyticAt (v : ι → ℂ) : AnalyticAt ℂ F v := by
  obtain ⟨P,hP⟩ := exists_eval F hf hom
  rw [← _root_.funext hP]
  exact eval_analyticAt P v

end Homogeneous
end Levi.EntirePolynomial
