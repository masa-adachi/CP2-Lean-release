import Levi.JNear
import Levi.JConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A first-order obstruction to a constrained minimum

The affine vector field has third coordinate zero. Normalizing a tangent
arc by its third coordinate therefore preserves the derivative at the
base point. Differentiating the squared Hermitian length along the real
diameter gives the critical-point identity for every complex phase.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology
variable {d : ℕ} {F : Form d} {S : Set Vec} {x : Vec}

private theorem square_deriv {u : ℂ → ℂ} {y : ℂ} (hu : HasDerivAt u y 0) :
    HasDerivAt (fun t : ℝ => (star (u t) * u t).re)
      (2 * (star (u 0) * y).re) 0 := by
  have h : HasDerivAt (fun t : ℝ => u t) y 0 :=
    (show HasDerivAt u y (↑(0:ℝ) : ℂ) by rwa [Complex.ofReal_zero]).comp_ofReal
  have hc : HasDerivAt (fun t : ℝ => star (u t)) (star y) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hc.mul h)).congr_deriv
  simp only [Complex.reCLM_apply,Complex.ofReal_zero,Complex.star_def,Complex.add_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem pair_deriv {u : ℂ → Vec} {y : Vec} (hu : HasDerivAt u y 0) :
    HasDerivAt (fun t : ℝ => pair (u t) (u t)) (2 * pair (u 0) y) 0 := by
  unfold pair
  rw [Finset.mul_sum]
  exact HasDerivAt.sum (A := fun i (t : ℝ) => (star (u t i) * u t i).re)
    (fun i _ => square_deriv (hasDerivAt_pi.mp hu i))

/-- Realize an affine tangent vector while remaining on the normalized slice. -/
private theorem affine_arc (hs : Admissible F S) (hx : x ∈ S) (hx2 : x 2 = 1)
    (a : ℂ) :
    ∃ u : ℂ → Vec, u 0 = x ∧ HasDerivAt u (a • field F x) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), u z ∈ S ∧ u z 2 = 1 := by
  have hn : x ≠ 0 := nonzero_of_coord (hx2.trans_ne one_ne_zero)
  have ha : ∑ i, F.A x i * (a • field F x) i = 0 := by
    simp [Fin.sum_univ_three,field]
    ring
  obtain ⟨u,h0,hd,hm⟩ := hs.arc hx hn (a • field F x) ha
  have h2 : u 0 2 = 1 := by rw [h0,hx2]
  have hv : HasDerivAt (fun z => u z 2) 0 0 := by
    simpa [field] using hasDerivAt_pi.mp hd 2
  have h2n := h2.trans_ne one_ne_zero
  refine ⟨fun z => (u z 2)⁻¹ • u z,?_,?_,?_⟩
  · simp [h0,hx2]
  · simpa only [h2,inv_one,one_smul,neg_zero,zero_div,zero_smul,add_zero] using
      (hv.inv h2n).smul hd
  · filter_upwards [hm,hv.continuousAt.eventually_ne h2n] with z hz hzn
    exact ⟨hs.scale hz _,inv_mul_cancel₀ hzn⟩

theorem critical_pair (hs : Admissible F S) (hx : x ∈ S) (hx2 : x 2 = 1)
    (hm : ∀ᶠ z in 𝓝 x, z ∈ S → z 2 = 1 →
      pair (field F x) (field F x) ≤ pair (field F z) (field F z)) (a : ℂ) :
    pair (field F x) ((fderiv ℂ (field F) x) (a • field F x)) = 0 := by
  obtain ⟨u,h0,hd,hu⟩ := affine_arc hs hx hx2 a
  have ht : Tendsto (fun t : ℝ => u (t:ℂ)) (𝓝 0) (𝓝 x) := by
    simpa only [Complex.ofReal_zero,h0] using
      hd.continuousAt.tendsto.comp (show Tendsto Complex.ofReal (𝓝 0) (𝓝 0) by
        simpa using Complex.continuous_ofReal.tendsto 0)
  have hmin : IsLocalMin (fun t : ℝ =>
      pair ((field F ∘ u) t) ((field F ∘ u) t)) 0 := by
    have hr : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [ht.eventually hm,hr.eventually hu] with t htm htu
    simpa only [Function.comp_apply,Complex.ofReal_zero,h0] using htm htu.1 htu.2
  have hδ := (field_diff F (u 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he := hmin.hasDerivAt_eq_zero (pair_deriv hδ)
  simp only [Function.comp_apply,h0] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

private theorem pair_left_scale (r : ℝ) (u v : Vec) :
    pair ((r:ℂ) • u) v = r * pair u v := by
  unfold pair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.star_def,map_mul,Complex.conj_ofReal,
    mul_assoc,Complex.re_ofReal_mul]

theorem critical_unit (hs : Admissible F S) (hx : x ∈ S) (hx2 : x 2 = 1)
    (hm : ∀ᶠ z in 𝓝 x, z ∈ S → z 2 = 1 →
      pair (field F x) (field F x) ≤ pair (field F z) (field F z)) (a : ℂ) :
    pair (unitField F x) ((fderiv ℂ (field F) x) (a • unitField F x)) = 0 := by
  unfold unitField
  rw [← Complex.ofReal_inv,smul_smul,pair_left_scale,critical_pair hs hx hx2 hm,mul_zero]

end Levi.CP2.Jouanolou
