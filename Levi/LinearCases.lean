import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Invariant lines for foliations of degree one

A homogeneous quadratic holomorphic covector annihilating the radial vector
has the form det(v,Xv,·) for some linear X. An eigenform of the dual of X
cuts out an invariant plane in homogeneous coordinates. No eigenvector,
quadratic presentation or nonvanishing hypothesis is required as input.
-/
noncomputable section
open Filter Set Topology
namespace Levi.LinearCases

abbrev V := Fin 3 → ℂ

/-- A scalar entire function homogeneous of weight two is a quadratic form.
On any affine line the divided difference after removing the quadratic term
has a removable value at both ends of the Riemann sphere. -/
theorem symmetric_derivative (A : V → ℂ) (hol : Differentiable ℂ A)
    (hom : ∀ (c : ℂ) v, A (c • v) = c ^ 2 * A v) (v w : V) :
    fderiv ℂ A v w = fderiv ℂ A w v := by
  let f (x y : V) := fun z : ℂ => A (x + z • y)
  let g (x y : V) := fun z : ℂ => dslope (f x y) 0 z - z * A y
  have hf (x y : V) (z : ℂ) :
      HasDerivAt (f x y) (fderiv ℂ A (x + z • y) y) z := by
    have h : HasDerivAt (fun t : ℂ => x + t • y) y z := by
      simpa using ((hasDerivAt_id' z).smul_const y).const_add x
    exact (hol _).hasFDerivAt.comp_hasDerivAt z h
  have hg (x y : V) : Differentiable ℂ (g x y) := by
    have hs : Differentiable ℂ (dslope (f x y) 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
        (differentiableOn_univ.mpr fun z => (hf x y z).differentiableAt))
    exact hs.sub (differentiable_id'.mul_const _)
  have hg0 (x y : V) : g x y 0 = fderiv ℂ A x y := by
    simp [g, dslope_same, (hf x y 0).deriv]
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have he : Tendsto (g v w) (cocompact ℂ) (𝓝 (g w v 0)) := by
    apply ((hg w v).continuous.continuousAt.tendsto.comp hinv).congr'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    change z ≠ 0 at hz
    have hs : z • (w + z⁻¹ • v) = v + z • w := by
      rw [smul_add, smul_inv_smul₀ hz, add_comm]
    have h := hom z (w + z⁻¹ • v)
    rw [hs] at h
    simp only [Function.comp_apply, g, dslope_of_ne _ hz, dslope_of_ne _ (inv_ne_zero hz),
      slope_def_field, f, zero_smul, add_zero, sub_zero, h]
    field_simp
    ring
  rw [← hg0, ← hg0 w v]
  exact (hg v w).apply_eq_of_tendsto_cocompact 0 he

theorem euler (A : V → ℂ) (hol : Differentiable ℂ A)
    (hom : ∀ (c : ℂ) v, A (c • v) = c ^ 2 * A v) (v : V) :
    fderiv ℂ A v v = 2 * A v := by
  have h : HasDerivAt (fun z : ℂ => z • v) v 1 := by
    simpa using (hasDerivAt_id' (1 : ℂ)).smul_const v
  have hd := (hol _).hasFDerivAt.comp_hasDerivAt 1 h
  have he : A ∘ (fun z : ℂ => z • v) = fun z : ℂ => z ^ 2 * A v :=
    funext fun z => hom z v
  rw [he, one_smul] at hd
  simpa using hd.unique (((hasDerivAt_id' (1 : ℂ)).pow 2).mul_const (A v))

/-- The determinant in the order v, x, w. -/
def triple (v x w : V) : ℂ :=
  (v 1 * x 2 - v 2 * x 1) * w 0 + (v 2 * x 0 - v 0 * x 2) * w 1 +
  (v 0 * x 1 - v 1 * x 0) * w 2

private def e := Pi.basisFun ℂ (Fin 3)

private theorem expand (v : V) :
    v 0 • e 0 + v 1 • e 1 + v 2 • e 2 = v := by
  simpa [e, Fin.sum_univ_three] using (Pi.basisFun ℂ (Fin 3)).sum_repr v

private theorem expand_form (L : V →ₗ[ℂ] ℂ) (v : V) :
    L v = v 0 * L (e 0) + v 1 * L (e 1) + v 2 * L (e 2) := by
  conv_lhs => rw [← expand v]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem alternating (L : V →ₗ[ℂ] ℂ) (v x w y : V) :
    L y * triple v x w =
      L v * triple y x w + L x * triple v y w + L w * triple v x y := by
  rw [expand_form L y, expand_form L v, expand_form L x, expand_form L w]
  unfold triple
  ring

private theorem pencil_hol (X Y : Module.End ℂ (Module.Dual ℂ V)) :
    Differentiable ℂ (fun z : ℂ => LinearMap.det (z • X - Y)) := by
  have he (z : ℂ) : LinearMap.det (z • X - Y) =
      (z • (LinearMap.toMatrix e.dualBasis e.dualBasis X) -
      LinearMap.toMatrix e.dualBasis e.dualBasis Y).det := by
    rw [← LinearMap.det_toMatrix e.dualBasis, map_sub, map_smul]
  simp only [he, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- An eigenform in three variables. The reciprocal characteristic determinant
would be entire with limit zero at infinity if there were no eigenvalue. -/
theorem eigenform (X : V →ₗ[ℂ] V) :
    ∃ (L : V →ₗ[ℂ] ℂ) (a : ℂ), L ≠ 0 ∧ ∀ v, L (X v) = a * L v := by
  let D := X.dualMap
  let I : Module.End ℂ (Module.Dual ℂ V) := LinearMap.id
  have ex : ∃ a : ℂ, LinearMap.det (a • I - D) = 0 := by
    by_contra! hn
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hd : Tendsto (fun z : ℂ => LinearMap.det (I - z⁻¹ • D)) (cocompact ℂ) (𝓝 1) := by
      have h := ((pencil_hol (-D) (-I)).continuous.tendsto 0).comp hinv
      simpa [Function.comp_def, I, sub_eq_add_neg, add_comm] using h
    have hlim : Tendsto (fun z : ℂ => (LinearMap.det (z • I - D))⁻¹)
        (cocompact ℂ) (𝓝 0) := by
      have hp := (hinv.pow 3).div hd one_ne_zero
      simp only [zero_pow (by decide : 3 ≠ 0), zero_div] at hp
      apply hp.congr'
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      change z ≠ 0 at hz
      have h : z • I - D = z • (I - z⁻¹ • D) := by rw [smul_sub, smul_inv_smul₀ hz]
      rw [h, LinearMap.det_smul, Module.finrank_eq_card_basis e.dualBasis, Fintype.card_fin]
      simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_pow]
    exact inv_ne_zero (hn 0) (((pencil_hol I D).inv hn).apply_eq_of_tendsto_cocompact 0 hlim)
  obtain ⟨a,ha⟩ := ex
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero ha).ne'
  refine ⟨L,a,hne,fun v => ?_⟩
  have eq : a • L = D L := sub_eq_zero.mp (LinearMap.mem_ker.mp hL)
  exact congrArg (fun F : Module.Dual ℂ V => F v) eq.symm

/-- Every projective linear vector field has an invariant line. -/
theorem invariant_linear {A : V → V} (X : V →ₗ[ℂ] V)
    (h : ∀ v w, (∑ j, A v j * w j) = triple v (X v) w) :
    ∃ L : V →L[ℂ] ℂ, L ≠ 0 ∧ ∀ v, v ≠ 0 → L v = 0 →
      ∃ c : ℂ, ∀ w, (∑ j, A v j * w j) = c * L w := by
  obtain ⟨L,a,hL,he⟩ := eigenform X
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! hh
    exact hL (LinearMap.ext hh)
  refine ⟨LinearMap.toContinuousLinearMap L, ?_, ?_⟩
  · intro h0
    exact hy (show (LinearMap.toContinuousLinearMap L) y = 0 by rw [h0]; rfl)
  intro v _ hv
  change L v = 0 at hv
  refine ⟨triple v (X v) y / L y, fun w => ?_⟩
  change (∑ j, A v j * w j) = _ * L w
  have hh := alternating L v (X v) w y
  rw [he, hv, mul_zero, zero_mul, zero_mul, zero_add, zero_add] at hh
  rw [h, div_mul_eq_mul_div, eq_div_iff hy, mul_comm, hh, mul_comm]

/-- Differentiating the radial identity in direction w. -/
private theorem radial_diff (A : V → V) (hol : ∀ j, Differentiable ℂ (fun v => A v j))
    (radial : ∀ v, (∑ j, A v j * v j) = 0) (v w : V) :
    (∑ j, (fderiv ℂ (fun x => A x j) v w * v j + A v j * w j)) = 0 := by
  have h : HasFDerivAt (fun x => ∑ j, A x j * x j)
      (∑ j, (A v j • (ContinuousLinearMap.proj j : V →L[ℂ] ℂ) +
        v j • fderiv ℂ (fun x => A x j) v)) v := by
    apply HasFDerivAt.sum
    exact fun j _ => (hol j v).hasFDerivAt.mul (hasFDerivAt_apply j v)
  rw [show (fun x => ∑ j, A x j * x j) = fun _ => 0 from funext radial] at h
  have eq := congrArg (fun L : V →L[ℂ] ℂ => L w) (h.unique (hasFDerivAt_const (0 : ℂ) v))
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, add_comm, mul_comm] using eq

private def rot (D : Fin 3 → V →L[ℂ] ℂ) : V :=
  ![(D 1 (e 2) - D 2 (e 1))/3, (D 2 (e 0) - D 0 (e 2))/3,
    (D 0 (e 1) - D 1 (e 0))/3]

private theorem skew (D : Fin 3 → V →L[ℂ] ℂ) (v w : V) :
    3 * triple v (rot D) w =
      (∑ j, D j v * w j) - ∑ j, D j w * v j := by
  have h (j : Fin 3) (x : V) :
      D j x = x 0 * D j (e 0) + x 1 * D j (e 1) + x 2 * D j (e 2) :=
    expand_form (D j).toLinearMap x
  simp [Fin.sum_univ_three, h _ v, h _ w, triple, rot]
  ring

/-- Recovery of the linear vector field from the exterior derivative. -/
theorem linear_presentation (A : V → V) (hol : ∀ j, Differentiable ℂ (fun v => A v j))
    (hom : ∀ (c : ℂ) v j, A (c • v) j = c ^ 2 * A v j)
    (radial : ∀ v, (∑ j, A v j * v j) = 0) :
    ∃ X : V →ₗ[ℂ] V, ∀ v w, (∑ j, A v j * w j) = triple v (X v) w := by
  let D (i j : Fin 3) := (fderiv ℂ (fun x => A x j) (e i)).toLinearMap
  let X : V →ₗ[ℂ] V := LinearMap.pi ![
    (3 : ℂ)⁻¹ • (D 2 1 - D 1 2), (3 : ℂ)⁻¹ • (D 0 2 - D 2 0),
    (3 : ℂ)⁻¹ • (D 1 0 - D 0 1)]
  refine ⟨X, fun v w => ?_⟩
  let d (j : Fin 3) := fderiv ℂ (fun x => A x j) v
  have hd (i j : Fin 3) : D i j v = d j (e i) :=
    symmetric_derivative _ (hol j) (fun c x => hom c x j) _ _
  have hX : X v = rot d := by
    funext i
    fin_cases i <;> simp [X, rot, LinearMap.pi_apply, hd, div_eq_inv_mul]
  rw [hX]
  have hr : (∑ j, d j w * v j) + ∑ j, A v j * w j = 0 := by
    rw [← Finset.sum_add_distrib]
    exact radial_diff A hol radial v w
  have he : (∑ j, d j v * w j) = 2 * ∑ j, A v j * w j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show d j v = 2 * A v j from euler _ (hol j) (fun c x => hom c x j) _, mul_assoc]
  have hs := skew d v w
  rw [he] at hs
  linear_combination (hr - hs) / 3

/-- Degree one, in the homogeneous one-form convention. -/
theorem invariant_degree_one (A : V → V) (hol : ∀ j, Differentiable ℂ (fun v => A v j))
    (hom : ∀ (c : ℂ) v j, A (c • v) j = c ^ 2 * A v j)
    (radial : ∀ v, (∑ j, A v j * v j) = 0) :
    ∃ L : V →L[ℂ] ℂ, L ≠ 0 ∧ ∀ v, v ≠ 0 → L v = 0 →
      ∃ c : ℂ, ∀ w, (∑ j, A v j * w j) = c * L w := by
  obtain ⟨X,h⟩ := linear_presentation A hol hom radial
  exact invariant_linear X h


/-- A holomorphic function homogeneous of weight one is its first derivative
at zero. -/
theorem degree_zero_coeff (f : V → ℂ) (hf : Differentiable ℂ f)
    (hh : ∀ (c : ℂ) v, f (c • v) = c * f v) (v : V) :
    fderiv ℂ f 0 v = f v := by
  have h : HasDerivAt (fun z : ℂ => z • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have hd := (hf _).hasFDerivAt.comp_hasDerivAt 0 h
  have he : f ∘ (fun z : ℂ => z • v) = fun z : ℂ => z * f v :=
    funext fun z => hh z v
  rw [he, zero_smul] at hd
  simpa using hd.unique ((hasDerivAt_id' (0 : ℂ)).mul_const (f v))

/-- A radial one-form with linear coefficients comes from a constant vector. -/
theorem pencil_presentation (A : V → V) (hol : ∀ j, Differentiable ℂ (fun v => A v j))
    (hom : ∀ (c : ℂ) v j, A (c • v) j = c * A v j)
    (radial : ∀ v, (∑ j, A v j * v j) = 0) :
    ∃ x : V, ∀ v w, (∑ j, A v j * w j) = triple v x w := by
  let F (j : Fin 3) := (fderiv ℂ (fun x => A x j) 0).toLinearMap
  have hF (j : Fin 3) (x : V) : F j x = A x j :=
    degree_zero_coeff _ (hol j) (fun c v => hom c v j) x
  have expandA (v : V) (j : Fin 3) :
      A v j = v 0 * A (e 0) j + v 1 * A (e 1) j + v 2 * A (e 2) j := by
    simpa only [hF] using expand_form (F j) v
  have diag (i : Fin 3) : A (e i) i = 0 := by
    simpa [e, Pi.basisFun_apply, Pi.single_apply] using radial (e i)
  have skewA (i j : Fin 3) : A (e i) j = -(A (e j) i) := by
    have h (k : Fin 3) : A (e i + e j) k = A (e i) k + A (e j) k := by
      simp only [← hF, map_add]
    have hr := radial (e i + e j)
    simp only [h, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hr
    have get (l : Fin 3) (f : Fin 3 → ℂ) : (∑ k, f k * e l k) = f l := by
      simp [e, Pi.basisFun_apply, Pi.single_apply]
    rw [get i, get j, diag i, diag j, zero_add, add_zero, add_comm] at hr
    exact eq_neg_of_add_eq_zero_left hr
  refine ⟨![-A (e 1) 2, A (e 0) 2, -A (e 0) 1], fun v w => ?_⟩
  simp [Fin.sum_univ_three, expandA v, diag, skewA 1 0, skewA 2 0, skewA 2 1, triple]
  ring

private theorem annihilator (x : V) : ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ L x = 0 := by
  by_cases hx : x 0 = 0
  · refine ⟨LinearMap.proj 0, ?_, hx⟩
    intro he
    have hh := LinearMap.congr_fun he (1 : V)
    exact one_ne_zero (α := ℂ) hh
  let L : V →ₗ[ℂ] ℂ := x 0 • LinearMap.proj 1 - x 1 • LinearMap.proj 0
  refine ⟨L, ?_, ?_⟩
  · intro he
    exact hx (by simpa [L, e, Pi.basisFun_apply, Pi.single_apply] using
      LinearMap.congr_fun he (e 1))
  · change x 0 * x 1 - x 1 * x 0 = 0
    ring

theorem invariant_degree_zero (A : V → V) (hol : ∀ j, Differentiable ℂ (fun v => A v j))
    (hom : ∀ (c : ℂ) v j, A (c • v) j = c * A v j)
    (radial : ∀ v, (∑ j, A v j * v j) = 0) :
    ∃ L : V →L[ℂ] ℂ, L ≠ 0 ∧ ∀ v, v ≠ 0 → L v = 0 →
      ∃ c : ℂ, ∀ w, (∑ j, A v j * w j) = c * L w := by
  obtain ⟨x,h⟩ := pencil_presentation A hol hom radial
  obtain ⟨L,hL,hlx⟩ := annihilator x
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! hh
    exact hL (LinearMap.ext hh)
  refine ⟨LinearMap.toContinuousLinearMap L, ?_, ?_⟩
  · intro h0
    exact hy (show (LinearMap.toContinuousLinearMap L) y = 0 by rw [h0]; rfl)
  intro v _ hv
  change L v = 0 at hv
  refine ⟨triple v x y / L y, fun w => ?_⟩
  change (∑ j, A v j * w j) = _ * L w
  have hh := alternating L v x w y
  rw [hlx, hv, zero_mul, zero_mul, zero_add, zero_add] at hh
  rw [h, div_mul_eq_mul_div, eq_div_iff hy, mul_comm, hh, mul_comm]

end Levi.LinearCases
