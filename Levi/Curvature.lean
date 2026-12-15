import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessary conditions in Parts I and II

The local differential identities at a maximum, the harmonic moment
identities, and the normalizations of the intersection pairing are inputs.
The maximum argument, the strict moment comparison and constants are derived.
-/

noncomputable section

namespace Levi.Curvature

open Set

theorem lyapunov {m h lyap : ℝ} (hm : 0 < m)
    (hcanon : 2 * Real.pi * h * (m+3) = 1)
    (hn : lyap = -(2 * Real.pi * h * m)) :
    lyap = -m / (m+3) ∧ -1 < lyap ∧ lyap < 0 := by
  have hp : 0 < m+3 := by linarith
  have he : lyap = -m / (m+3) := by
    rw [eq_div_iff hp.ne', hn]
    linear_combination -m * hcanon
  rw [he]
  exact ⟨rfl, (lt_div_iff₀ hp).mpr (by linarith), div_neg_of_neg_of_pos (by linarith) hp⟩

def poly (x : ℝ) := 8*x^2 + 44*x

lemma poly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : poly x ≤ poly y := by
  unfold poly
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]

def test (t a r : ℝ) :=
  let k := 3*t+6
  let v := r*(16*t+44)
  t*(2*k-v)^2 + 4*k^2*t - (32*t+44)*a +
    r*((16*t+44)*(a-2*k*t) + 16*t*a)

theorem test_positive {t a r : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hr : 1 < r) :
    0 < test t a r := by
  let k := 3*t+6
  let v := r*(16*t+44)
  have hv : 4*k < v := by
    unfold k v
    nlinarith
  have h1 : 0 < v-2*k := by unfold k at *; linarith
  have h2 := sub_pos.mpr hv
  have he : test t a r = t*(v-2*k)*(v-4*k)+(r-1)*(32*t+44)*a := by
    unfold test k v
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg ht h1.le) h2.le)
    (mul_pos (mul_pos (sub_pos.mpr hr) (by positivity)) ha)

variable {X : Type*} [TopologicalSpace X]
def ratio (f A : C(X,ℝ)) (b ε : ℝ) (x : X) :=
  A x / (poly b + ε - poly (f x))

/-- After the leafwise differential identities, the comparison needs only
the Laplacian inequality at the putative maximum of the quotient. -/
theorem gradient [CompactSpace X] {f A : C(X,ℝ)} {b : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ b)
    (contact : ∀ ε : ℝ, 0 < ε → ∀ x, IsMaxOn (ratio f A b ε) univ x →
      0 < A x → test (f x) (A x) (ratio f A b ε x) ≤ 0) :
    ∀ x, A x ≤ poly b - poly (f x) := by
  intro x
  by_contra! h
  let ε := (A x - (poly b - poly (f x))) / 2
  have he : 0 < ε := by unfold ε; linarith
  have hd (y : X) : 0 < poly b + ε - poly (f y) := by
    linarith [poly_mono (hf y) (hb y)]
  have cont : Continuous (ratio f A b ε) := by
    unfold ratio poly
    exact A.continuous.div (by fun_prop) (fun y => (hd y).ne')
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set X).Nonempty from ⟨x, mem_univ x⟩) cont.continuousOn
  have hx : 1 < ratio f A b ε x := by
    rw [ratio, lt_div_iff₀ (hd x)]
    unfold ε
    linarith
  have hr := lt_of_lt_of_le hx (hy (mem_univ x))
  have ha : 0 < A y := by
    have h' := (lt_div_iff₀ (hd y)).mp hr
    linarith [hd y]
  exact not_lt.mpr (contact ε he y hy ha) (test_positive (hf y) ha hr)

/-- A positive normalized average on continuous functions. -/
structure Average (X : Type*) [TopologicalSpace X] where
  E : C(X,ℝ) →ₗ[ℝ] ℝ
  norm : E 1 = 1
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

namespace Average
variable (μ : Average X) {f A : C(X,ℝ)} {b u : ℝ}

theorem variance (hu : μ.E f = u) : u^2 ≤ μ.E (f^2) := by
  have h := μ.mono (f := (2*u) • f) (g := f^2 + (u^2) • (1 : C(X,ℝ))) (fun x => by
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.pow_apply,
      ContinuousMap.add_apply, smul_eq_mul]
    nlinarith [sq_nonneg (f x - u)])
  rw [map_add, map_smul, map_smul, hu, μ.norm, smul_eq_mul, smul_eq_mul] at h
  linarith

theorem cubic (hu : μ.E f = u) (hb : ∀ x, f x ≤ b) :
    μ.E (f^3) ≤ u^3 + (b+2*u)*(μ.E (f^2)-u^2) := by
  have h := μ.mono (f := f^3 + (2*u*b+u^2) • f)
      (g := (b+2*u) • (f^2) + (b*u^2) • (1 : C(X,ℝ))) (fun x => by
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.pow_apply,
      ContinuousMap.add_apply, smul_eq_mul]
    linarith [mul_nonneg (sub_nonneg.mpr (hb x)) (sq_nonneg (f x - u))])
  simp only [map_add, map_smul, hu, μ.norm, smul_eq_mul] at h
  linarith

/-- This is the weighted integrated gradient inequality in Part I. -/
theorem weighted (hu : μ.E f = u) (hb : ∀ x, f x ≤ 4*u)
    (hA : μ.E A = 6 * μ.E (f^2) + 12*u)
    (hfA : μ.E (f*A) = 3 * μ.E (f^3) + 6 * μ.E (f^2))
    (hg : ∀ x, A x ≤ poly b - poly (f x)) :
    56*u*μ.E (f^2)+224*u^2-11*μ.E (f^3)-50*μ.E (f^2) ≤ 3*u*poly b := by
  have h := μ.mono (f := (4*u) • A - f*A + (32*u-44) • (f^2) +
      (176*u) • f - (8 : ℝ) • (f^3))
    (g := (4*u*poly b) • (1 : C(X,ℝ)) - (poly b) • f) (fun x => by
      simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.pow_apply,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply, smul_eq_mul]
      have hp := mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.mpr (hb x))
      unfold poly at *
      linarith)
  simp only [map_sub, map_smul, map_add, hu, hA, hfA, μ.norm, smul_eq_mul] at h
  linarith

theorem strict_max (hun : 4 ≤ u) (hu : μ.E f = u) (hbn : 0 ≤ b) (hb : ∀ x, f x ≤ b)
    (hA : μ.E A = 6 * μ.E (f^2) + 12*u)
    (hfA : μ.E (f*A) = 3 * μ.E (f^3) + 6 * μ.E (f^2))
    (hg : ∀ x, A x ≤ poly b - poly (f x)) : 4*u/3 < b := by
  by_contra! hs
  have hw := μ.weighted hu (fun x => by linarith [hb x]) hA hfA hg
  have h3 := μ.cubic hu hb
  have hv := μ.variance hu
  have hc : 0 ≤ 56*u - 11*(b+2*u) - 50 := by linarith
  have hz := mul_nonneg hc (sub_nonneg.mpr hv)
  have hu' : 0 < u := by linarith
  have hlow : 15*u^2+58*u ≤ poly b := by
    apply le_of_mul_le_mul_left _ hu'
    linarith
  have hhi := poly_mono hbn hs
  unfold poly at hhi hlow
  nlinarith [mul_nonneg hu'.le (show 0 ≤ u-4 by linarith)]

theorem curvature_bound [CompactSpace X] {m : ℝ} (hm : 1 ≤ m)
    (hu : μ.E f = 2*(m+1)) (hbn : 0 ≤ b) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ b)
    (hA : μ.E A = 6 * μ.E (f^2) + 12*(2*(m+1)))
    (hfA : μ.E (f*A) = 3 * μ.E (f^3) + 6 * μ.E (f^2))
    (contact : ∀ ε : ℝ, 0 < ε → ∀ x, IsMaxOn (ratio f A b ε) univ x →
      0 < A x → test (f x) (A x) (ratio f A b ε x) ≤ 0) :
    -4-b < -4-8*(m+1)/3 ∧ -4-8*(m+1)/3 ≤ -28/3 := by
  have h := μ.strict_max (by linarith : 4 ≤ 2*(m+1)) hu hbn hb hA hfA (gradient hf hb contact)
  constructor <;> linarith

end Average

/-! ## Part II. Comparison with the curved radial model -/

def critical (t k v w d c r : ℝ) :=
  t*(r*v-2*k)*(r*v-4*k)+(r*(v+t*w)-d)*r*c

/-- The sign at a putative maximum, after subtraction of the model identity.
w denotes the derivative of v. -/
theorem radial_comparison {t k v w d c r : ℝ} (ht : 0 ≤ t)
    (hk : 0 < k) (hv : 4*k < v) (hd : 0 < d) (hc : 0 < c)
    (model : critical t k v w d c 1 = 0)
    (maximal : critical t k v w d c r ≤ 0) : r ≤ 1 := by
  by_contra! hr
  have hr' : 0 < r := by linarith
  have hw : 0 < 6*k*r*v - 8*k^2*(r+1) := by
    linarith [mul_pos (show 0 < 6*k*r by positivity) (sub_pos.mpr hv),
      mul_pos (show 0 < 8*k^2 by positivity) (sub_pos.mpr hr), sq_pos_of_pos hk]
  have id : critical t k v w d c r - r^2*critical t k v w d c 1 =
      (r-1)*(t*(6*k*r*v-8*k^2*(r+1))+d*r*c) := by unfold critical; ring
  rw [model, mul_zero, sub_zero] at id
  rw [id] at maximal
  exact not_lt.mpr maximal (mul_pos (sub_pos.mpr hr)
    (add_pos_of_nonneg_of_pos (mul_nonneg ht hw.le) (by positivity)))

def meanModel (y : ℝ) := 2/(3*y)-2
def quotientModel (y : ℝ) := (3*y+5)*(3*y+8)/(9*(y+1)*(y+3))
def sharpExcess (m : ℝ) :=
  2*(m+1)*(5*m+11)*(8*m+17)/((3*m+7)*(9*m+19))

theorem quotient_decreasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    quotientModel y < quotientModel x := by
  have hy := hx.trans hxy
  unfold quotientModel
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < (y-x)*(27*x*y+117*(x+y)+387) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  linarith

theorem sharp_formula {m : ℝ} (hm : 1 ≤ m) :
    let y := 1/(3*(m+2))
    meanModel y = 2*(m+1) ∧ meanModel y * quotientModel y = sharpExcess m := by
  have : 0 < m := by linarith
  dsimp [meanModel, quotientModel, sharpExcess]
  constructor <;> field_simp <;> ring

theorem sharp_constant {m : ℝ} (hm : 1 ≤ m) : 40/7 ≤ sharpExcess m := by
  have : 0 < m := by linarith
  unfold sharpExcess
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hp := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 560*m^2 + 2462*m + 2702 by positivity)
  linarith

/-- The strict weighted distribution comparison is an analytic input.
It is not replaced by a non-strict inequality in this deduction. -/
theorem model_bound {m y b : ℝ} (hm : 1 ≤ m) (hy : 0 < y)
    (hmean : 2*(m+1) < meanModel y)
    (hmax : b = meanModel y * quotientModel y) :
    -4-b < -4-sharpExcess m ∧ -4-sharpExcess m ≤ -68/7 := by
  have hp : 0 < m := by linarith
  let y₀ := 1/(3*(m+2))
  have h0 : 0 < y₀ := by unfold y₀; positivity
  obtain ⟨he,hb⟩ := sharp_formula hm
  have hsmall : y < y₀ := by
    by_contra! h
    have h' := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (show 0 < 3*y₀ by positivity) (show 3*y₀ ≤ 3*y by linarith)
    have hm' : meanModel y ≤ meanModel y₀ := sub_le_sub_right h' _
    change meanModel y₀ = _ at he
    linarith
  have hq := quotient_decreasing hy hsmall
  have hq' : 0 < quotientModel y₀ := by unfold quotientModel; positivity
  change meanModel y₀ * quotientModel y₀ = _ at hb
  change meanModel y₀ = _ at he
  have hlt := mul_lt_mul_of_pos_left hq (show 0 < meanModel y by linarith)
  have hlt' := mul_lt_mul_of_pos_right (show meanModel y₀ < meanModel y by linarith) hq'
  constructor <;> linarith [sharp_constant hm]

/-- S is E[Schwarzian²], p₂ is E[|∇u|⁴]. H and B are E[|H₀|²] and
E[⟨H₀,D₀⟩]. The integrated Bochner and integration-by-parts identities
are hypotheses, as is the local expression for the Schwarzian. -/
theorem schwarzian_variance {δ p₂ H B S : ℝ} (hd : 0 < δ)
    (bochner : H = δ*(1-δ) + p₂/2)
    (ibp : B = δ^2 - p₂/2)
    (localNorm : S = 8/δ^2 * (H - 2*B/δ + p₂/(2*δ^2))) :
    S = 4*(1/δ^2-1) + 4*(1+δ)^2/δ^4 * (p₂-δ^2) := by
  rw [localNorm, bochner, ibp]
  field_simp
  ring

theorem schwarzian_strict {δ p₂ H B S : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (bochner : H = δ*(1-δ) + p₂/2) (ibp : B = δ^2 - p₂/2)
    (localNorm : S = 8/δ^2 * (H - 2*B/δ + p₂/(2*δ^2)))
    (var : δ^2 ≤ p₂) (constantCase : p₂ = δ^2 → δ^2 = δ) :
    4*(1/δ^2-1) < S := by
  have hvar : 0 < p₂ - δ^2 := by
    refine sub_pos.mpr (lt_of_le_of_ne var ?_)
    intro h
    nlinarith [constantCase h.symm]
  rw [schwarzian_variance hd bochner ibp localNorm]
  exact lt_add_of_pos_right _ (by positivity)

end Levi.Curvature
