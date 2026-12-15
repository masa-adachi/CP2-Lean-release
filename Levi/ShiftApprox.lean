import Levi.ConeDensity
import Levi.ConePolyPoisson

/-!
# Uniform approximation by the range of the shifted Laplacian

For k positive, the operator −Δ + k maps each finite projective
polynomial filtration level onto itself. The degree-lowering formula
reduces inversion to lower levels. At degree zero divide by k.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Levi.Transverse
open scoped ContDiff Manifold

variable {k : ℝ}

private theorem lap_constant (c : ℝ) (x : P) : lap (fun _ => c) x = 0 := by
  have he (j : Fin 3) : line (fun _ => c) (liftP x) j = fun _ => c := rfl
  simp [lap,lapAt,he,planarLap]

/-- Exact polynomial solution, with no increase in the degree bound. -/
theorem PolynomialAt.shifted_inverse {n : ℕ} {f : P → ℝ} (hf : PolynomialAt n f)
    (hk : 0 < k) :
    ∃ ψ : P → ℝ, PolynomialAt n ψ ∧ ∀ x, -lap ψ x + k * ψ x = f x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨p,hp,he⟩ := hf
    obtain ⟨c,hc⟩ := hp.degree_zero rfl
    refine ⟨fun _ => c / k,PolynomialAt.const_grade _ _,?_⟩
    intro x
    have h := he (liftP x) (liftP_ne x)
    simp only [hc,point_liftP,pow_zero,one_mul] at h
    rw [lap_constant,neg_zero,zero_add,mul_div_cancel₀ _ hk.ne',h]
  | succ n ih =>
    let a := 4 * ((n : ℝ) + 1) * ((n : ℝ) + 3)
    have ha : 0 < a := by unfold a; positivity
    have hn : k + a ≠ 0 := (add_pos hk ha).ne'
    obtain ⟨u,hu,he⟩ := ih hf.lower
    refine ⟨fun y => (k+a)⁻¹ * (u y + f y),?_,?_⟩
    · simpa only [zero_add] using
        (PolynomialAt.const_grade 0 (k+a)⁻¹).mul ((hu.raiseGrade 1).add_grade hf)
    intro x
    have h : -lap u x + k * u x = lap f x + a * f x := he x
    rw [lap_scaled (f := fun y => u y + f y) _ ((hu.smooth x).add (hf.smooth x)),
      lap_add (hu.smooth x) (hf.smooth x)]
    field_simp
    linarith only [h]

theorem shifted_approx (hk : 0 < k) (h : P → ℝ) (hh : Continuous h) {ε : ℝ} (he : 0 < ε) :
    ∃ ψ : P → ℝ, (∀ x, SmoothScalarAt ψ x) ∧ ∀ x, |-lap ψ x + k * ψ x - h x| < ε := by
  obtain ⟨_,_,hp,hp'⟩ := polynomial_dense h hh he
  obtain ⟨ψ,hψ,hs⟩ := hp.shifted_inverse hk
  exact ⟨ψ,hψ.smooth,fun x => by rw [hs]; exact hp' x⟩

end Levi.CP2.ConeMetric
