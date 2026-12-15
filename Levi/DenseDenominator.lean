import Levi.TaylorPolynomial
import Levi.ProjectiveFoliation
import Levi.EntirePolynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Density of projective points with nonvanishing denominator

Homogeneity makes the zero condition independent of the chosen lift.
If the polynomial vanished on a nonempty projective open set, its
pullback to the cone would vanish on a neighborhood of a nonzero vector.
The analytic identity principle then gives the zero polynomial.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MvPolynomial

variable {Q : MvPolynomial (Fin 3) ℂ} {n : ℕ} {S : Set P}

theorem eval_scale (hQ : Q.IsHomogeneous n) (c : ℂ) (v : Vec) :
    MvPolynomial.eval (c • v) Q = c ^ n * MvPolynomial.eval v Q := by
  rw [eval_eq,eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i = n := by
    simpa only [Finsupp.weight_apply,Pi.one_apply,smul_eq_mul,mul_one,Finsupp.sum]
      using hQ (mem_support_iff.mp hd)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

theorem dense_denominator (hQ : Q.IsHomogeneous n) (hne : Q ≠ 0) (ho : IsOpen S) :
    S ⊆ closure {y | y ∈ S ∧ ∀ v : Vec, v ≠ 0 → point v = y → MvPolynomial.eval v Q ≠ 0} := by
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mk_surjective y
  by_contra hbad
  have h₀ := (continuousAt_point hv).preimage_mem_nhds (by
    rw [point_eq hv]
    exact inter_mem (ho.mem_nhds hy) (isClosed_closure.isOpen_compl.mem_nhds hbad))
  have hz : (fun w : Vec => MvPolynomial.eval w Q) =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [h₀,continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw hw'
    by_contra hn
    apply hw.2
    apply subset_closure
    refine ⟨hw.1,?_⟩
    intro u hu he
    have hw₀ : w ≠ 0 := hw'
    rw [point_eq hu,point_eq hw₀] at he
    obtain ⟨c,hc,rfl⟩ := (mk_eq_iff hw₀ hu).mp he.symm
    rw [eval_scale hQ]
    exact mul_ne_zero (pow_ne_zero _ hc) hn
  have ha : AnalyticOnNhd ℂ (fun w : Vec => MvPolynomial.eval w Q) univ :=
    fun w _ => Levi.EntirePolynomial.eval_analyticAt Q w
  have he := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz
  exact hne (hQ.eq_zero_of_forall_eval_eq_zero (fun w => congrFun he w))

end Levi.CP2
