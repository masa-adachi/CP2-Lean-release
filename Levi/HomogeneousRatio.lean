import Levi.TaylorPolynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Radially constant quotients of analytic germs

If two holomorphic germs at the vertex of a cone have a prescribed
ratio on each punctured ray, then the same identity holds separately in
every homogeneous degree. One ray with nonzero denominator germ suffices
to choose a degree giving a nontrivial polynomial denominator.

The existence of the two analytic germs is an input here.
-/

noncomputable section
namespace Levi.CP2
open Filter Topology MvPolynomial

variable {P Q r : Vec → ℂ} {p q : FormalMultilinearSeries ℂ Vec ℂ} {S : Set Vec}

private theorem radial_series (hP : HasFPowerSeriesAt P p 0) (x : Vec) :
    HasFPowerSeriesAt (fun t : ℂ => P (t • x))
      (p.compContinuousLinearMap (ContinuousLinearMap.toSpanSingleton ℂ x)) 0 := by
  have ht : Tendsto (fun t : ℂ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul continuous_const :
      Continuous (fun t : ℂ => t • x)).tendsto 0
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [ht.eventually hP.eventually_hasSum] with t h
  simp only [zero_add] at h ⊢
  simp_rw [← FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  exact h

/-- Comparison in every degree by uniqueness of one-variable expansions. -/
theorem radial_taylor_eq (hP : HasFPowerSeriesAt P p 0) (hQ : HasFPowerSeriesAt Q q 0)
    (heq : ∀ x ∈ S, ∀ᶠ t : ℂ in 𝓝[≠] 0, P (t • x) = r x * Q (t • x))
    (n : ℕ) {x : Vec} (hx : x ∈ S) :
    p n (fun _ => x) = r x * q n (fun _ => x) := by
  have hp := radial_series hP x
  have hq := (radial_series hQ x).const_smul (c := r x)
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (heq x hx)
  have h := hp.eq_formalMultilinearSeries_of_eventually hq (by
    filter_upwards [eventually_nhdsWithin_iff.mp (heq x hx)] with t ht
    by_cases ht' : t = 0
    · subst t
      exact h0
    · exact ht ht')
  have hv := congrArg (fun a : FormalMultilinearSeries ℂ ℂ ℂ => a n (fun _ => 1)) h
  change p n (fun _ => (1 : ℂ) • x) = r x * q n (fun _ => (1 : ℂ) • x) at hv
  simpa only [one_smul] using hv

/-- Detect a nonzero diagonal coefficient by summing on one complex ray. -/
theorem exists_radial_taylor_ne (hQ : HasFPowerSeriesAt Q q 0) {x : Vec}
    (hne : ∃ᶠ t : ℂ in 𝓝[≠] 0, Q (t • x) ≠ 0) :
    ∃ n : ℕ, q n (fun _ => x) ≠ 0 := by
  by_contra! hz
  obtain ⟨t,ht,hs⟩ := (hne.and_eventually
    ((radial_series hQ x).eventually_hasSum.filter_mono nhdsWithin_le_nhds)).exists
  simp only [zero_add] at hs
  apply ht
  refine hs.unique ?_
  have hh (n : ℕ) : q n (fun _ => t • x) = 0 := by
    simpa only [hz,smul_zero] using (q n).map_smul_univ (fun _ => t) (fun _ => x)
  change HasSum (fun n => q n (fun _ => t • x)) 0
  simp_rw [hh]
  exact hasSum_zero

/-- A polynomial presentation of equal homogeneous degrees, with denominator
nonzero somewhere on the given set of directions. The identity is stated
without division so that it holds even at a zero of the denominator. -/
theorem exists_homogeneous_ratio (hP : HasFPowerSeriesAt P p 0)
    (hQ : HasFPowerSeriesAt Q q 0)
    (heq : ∀ x ∈ S, ∀ᶠ t : ℂ in 𝓝[≠] 0, P (t • x) = r x * Q (t • x))
    (hne : ∃ x ∈ S, ∃ᶠ t : ℂ in 𝓝[≠] 0, Q (t • x) ≠ 0) :
    ∃ n : ℕ, ∃ A B : MvPolynomial (Fin 3) ℂ, A.IsHomogeneous n ∧ B.IsHomogeneous n ∧
      (∃ x ∈ S, MvPolynomial.eval x B ≠ 0) ∧
      ∀ x ∈ S, MvPolynomial.eval x A = r x * MvPolynomial.eval x B := by
  obtain ⟨x,hx,hne⟩ := hne
  obtain ⟨n,hn⟩ := exists_radial_taylor_ne hQ hne
  obtain ⟨A,hA,ha⟩ := exists_taylorPolynomial (p n)
  obtain ⟨B,hB,hb⟩ := exists_taylorPolynomial (q n)
  refine ⟨n,A,B,hA,hB,⟨x,hx,by rwa [hb]⟩,fun y hy => ?_⟩
  rw [ha,hb,radial_taylor_eq hP hQ heq n hy]

end Levi.CP2
