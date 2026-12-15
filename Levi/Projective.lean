import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complex projective plane

We represent a complex line by its Hermitian projection matrix in the
standard coordinates on ℂ³. The topology is the subspace topology. The
proof of compactness uses the unit sphere for the Pi (supremum) norm,
while the denominator of the projection is the squared Euclidean norm.
For path connectedness we join every point to [1:1:1] in a common
affine chart.
-/

noncomputable section
namespace Levi.CP2

open Set
open scoped ComplexConjugate

abbrev Vec := Fin 3 → ℂ
abbrev Mat := Fin 3 → Fin 3 → ℂ

def weight (v : Vec) : ℝ := ∑ k, ‖v k‖ ^ 2

def proj (v : Vec) : Mat := fun i j => v i * conj (v j) / (weight v : ℂ)

abbrev P := {p : Mat // ∃ v : Vec, v ≠ 0 ∧ proj v = p}

def mk (v : Vec) (h : v ≠ 0) : P := ⟨proj v, v, h, rfl⟩

theorem mk_surjective (p : P) : ∃ v : Vec, ∃ h : v ≠ 0, mk v h = p := by
  obtain ⟨v,hv,he⟩ := p.2
  exact ⟨v,hv,Subtype.ext he⟩

variable {v w : Vec} {i j : Fin 3}

theorem nonzero_coord (hv : v ≠ 0) : ∃ i, v i ≠ 0 :=
  not_forall.mp (fun h => hv (funext h))

theorem nonzero_of_coord (hi : v i ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact hi rfl

theorem weight_pos (hv : v ≠ 0) : 0 < weight v := by
  obtain ⟨i, hi⟩ := nonzero_coord hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩

theorem weight_ne (hv : v ≠ 0) : (weight v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos hv).ne'

theorem weight_smul (c : ℂ) (v : Vec) : weight (c • v) = ‖c‖ ^ 2 * weight v := by
  simp only [weight, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem proj_smul (v : Vec) {c : ℂ} (hc : c ≠ 0) : proj (c • v) = proj v := by
  funext i j
  have h : c * conj c ≠ 0 := mul_ne_zero hc ((map_ne_zero _).mpr hc)
  simp only [proj, Pi.smul_apply, smul_eq_mul, map_mul, weight_smul,
    Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  rw [show c * v i * (conj c * conj (v j)) = c * conj c * (v i * conj (v j)) by ring,
    mul_div_mul_left _ _ h]

theorem proj_diag_ne : proj v i i ≠ 0 ↔ v i ≠ 0 := by
  constructor
  · intro h he
    simp [proj, he] at h
  · intro hi
    exact div_ne_zero (mul_ne_zero hi ((map_ne_zero _).mpr hi)) (weight_ne (nonzero_of_coord hi))

theorem proj_ratio (hi : v i ≠ 0) (j : Fin 3) : proj v j i / proj v i i = v j / v i := by
  unfold proj
  rw [div_div_div_cancel_right₀ (weight_ne (nonzero_of_coord hi)),
      mul_div_mul_right _ _ ((map_ne_zero _).mpr hi)]

/-- The fibers on punctured affine space are precisely the nonzero scalar orbits. -/
theorem mk_eq_iff (hv : v ≠ 0) (hw : w ≠ 0) :
    mk v hv = mk w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro he
    have eq : proj v = proj w := congrArg Subtype.val he
    obtain ⟨i, hi⟩ := nonzero_coord hv
    have wi : w i ≠ 0 := proj_diag_ne.mp (by rw [← eq]; exact proj_diag_ne.mpr hi)
    refine ⟨w i / v i, div_ne_zero wi hi, ?_⟩
    funext j
    have e : v j / v i = w j / w i := by rw [← proj_ratio hi, eq, proj_ratio wi]
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm (w i), ← div_mul_eq_mul_div,
        e, div_mul_cancel₀ _ wi]
  · rintro ⟨c,hc,rfl⟩
    exact Subtype.ext (proj_smul _ hc).symm

theorem continuous_weight : Continuous weight :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).norm.pow 2

theorem continuousAt_proj (hv : v ≠ 0) : ContinuousAt proj v := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact ((continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))).continuousAt.div
    (Complex.continuous_ofReal.comp continuous_weight).continuousAt (weight_ne hv)

theorem sphere_ne (hv : v ∈ Metric.sphere (0 : Vec) 1) : v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; exact one_ne_zero)

theorem sphere_image :
    proj '' Metric.sphere (0 : Vec) 1 = {p : Mat | ∃ v : Vec, v ≠ 0 ∧ proj v = p} := by
  ext p
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨v,sphere_ne hv,he⟩
  · rintro ⟨v,hv,he⟩
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h : (‖v‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
    refine ⟨(‖v‖ : ℂ)⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_, (proj_smul _ h).trans he⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]

/-- Quotient map from the unit sphere of the supremum norm. -/
def unit (v : Metric.sphere (0 : Vec) 1) : P := mk v.val (sphere_ne v.property)

theorem continuous_unit : Continuous unit := by
  have h : Continuous (fun v : Metric.sphere (0 : Vec) 1 => proj v.val) :=
    continuous_iff_continuousAt.mpr fun v =>
      (continuousAt_proj (sphere_ne v.property)).comp continuousAt_subtype_val
  exact h.subtype_mk (fun v => (unit v).property)

theorem unit_surjective : Function.Surjective unit := by
  intro p
  have hp : p.val ∈ proj '' Metric.sphere (0 : Vec) 1 := by
    rw [sphere_image]
    exact p.property
  obtain ⟨v,hv,he⟩ := hp
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

instance : CompactSpace P := by
  constructor
  rw [← Set.range_eq_univ.mpr unit_surjective]
  exact isCompact_range continuous_unit

instance : PathConnectedSpace P := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  let u : Vec := fun _ => 1
  refine ⟨proj u, ⟨u, nonzero_of_coord (i := 0) one_ne_zero, rfl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨i,hi⟩ := nonzero_coord hv
  let A := {w : Vec | w i = 1}
  have ne : ∀ w ∈ A, w ≠ 0 := by
    intro w hw
    exact nonzero_of_coord (i := i) (ne_of_eq_of_ne hw one_ne_zero)
  have convex : Convex ℝ A := by
    intro x hx y hy a b _ _ hab
    change x i = 1 at hx
    change y i = 1 at hy
    change (a • x + b • y) i = 1
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hx, hy, ← add_smul, hab, one_smul]
  have path := (convex.isPathConnected ⟨u, rfl⟩).image' (f := proj)
    (fun w hw => (continuousAt_proj (ne w hw)).continuousWithinAt)
  have hmem : proj v ∈ proj '' A :=
    ⟨(v i)⁻¹ • v, show ((v i)⁻¹ • v) i = 1 by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi], proj_smul v (inv_ne_zero hi)⟩
  apply (path.joinedIn _ ⟨u,rfl,rfl⟩ _ hmem).mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,ne w hw,rfl⟩

end Levi.CP2
