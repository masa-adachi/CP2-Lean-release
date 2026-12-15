import Levi.ConeHomogeneous
import Levi.ConePolyTrace

/-!
# Exact inversion modulo constants on polynomial functions

For an expression of grade n+1 the operator Δ + 4(n+1)(n+3) lowers
the grade. Inversion of Δ up to a single additive constant then uses
finite induction. No spectral theorem or completeness of eigenfunctions
is required.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse
open scoped ContDiff Manifold
variable {f : P → ℝ} {n : ℕ}

theorem PolynomialAt.lower (hf : PolynomialAt (n+1) f) :
    PolynomialAt n (fun x => lap f x + 4 * ((n:ℝ)+1) * ((n:ℝ)+3) * f x) := by
  have hs := hf.smooth
  obtain ⟨p,hp,he⟩ := hf
  rw [show n + 1 + (n + 1) = n + n + 2 by omega] at hp
  refine ⟨_,hp.trace,?_⟩
  intro v hv
  refine Eq.trans ?_ (radial_trace n hv hs)
  apply Finset.sum_congr rfl
  intro j _
  apply planarLap_congr
  have ha : axis v j 0 ≠ 0 := by rwa [axis_zero]
  filter_upwards [(axis_analytic v j 0).continuousAt.eventually_ne ha] with z hz
  exact he _ hz

theorem lap_scaled (c : ℝ) {x : P} (hf : SmoothScalarAt f x) :
    lap (fun y => c * f y) x = c * lap f x := by
  have hl (j : Fin 3) : ContDiffAt ℝ ∞ (line f (liftP x) j) 0 := by
    have hs := smooth_liftP hf
    have ht : ContDiffAt ℝ ∞ (f ∘ point) (axis (liftP x) j 0) := by rwa [axis_zero]
    exact ht.comp 0 ((axis_analytic _ _ _).contDiffAt.restrict_scalars ℝ)
  unfold lap lapAt
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => lap_const_mul c (hl j))

theorem PolynomialAt.poisson (hf : PolynomialAt n f) :
    ∃ (ψ : P → ℝ) (c : ℝ), (∀ x, SmoothScalarAt ψ x) ∧ ∀ x, lap ψ x + f x = c := by
  induction n generalizing f with
  | zero =>
    obtain ⟨p,hp,he⟩ := hf
    obtain ⟨c,hc⟩ := hp.degree_zero rfl
    refine ⟨fun _ => 0,c,fun _ => contMDiffAt_const,?_⟩
    intro x
    have hh := he (liftP x) (liftP_ne x)
    simp only [hc,point_liftP,pow_zero,one_mul] at hh
    have hz : lap (fun _ => 0) x = 0 := by
      simpa using (lap_scaled 0 (f := fun _ => (0 : ℝ)) (x := x) contMDiffAt_const)
    rw [hz,zero_add,hh]
  | succ n ih =>
    let a := 4 * ((n:ℝ)+1) * ((n:ℝ)+3)
    have ha : a ≠ 0 := by unfold a; positivity
    obtain ⟨u,c,hu,he⟩ := ih hf.lower
    refine ⟨fun y => a⁻¹ * (u y + f y),a⁻¹ * c,
      fun y => contMDiffAt_const.mul ((hu y).add (hf.smooth y)),?_⟩
    intro x
    rw [lap_scaled (f := fun y => u y + f y) a⁻¹ ((hu x).add (hf.smooth x)),lap_add (hu x) (hf.smooth x)]
    have h : lap u x + (lap f x + a * f x) = c := he x
    rw [← h]
    field_simp
    ring

end Levi.CP2.ConeMetric
