import Levi.Polarization
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Countable polynomial covers of holomorphic discs

Each mixed polynomial is real analytic along a lifted disc. All members
of the family are real analytic on the same ball. Baire category gives
one identity on an open subset and analytic continuation brings it back
to the center of the ball.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric MvPolynomial

theorem real_analytic_along_disc {v : ℂ → Vec} {z : ℂ} (ha : AnalyticAt ℂ v z)
    (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    AnalyticAt ℝ (fun t => eval (Sum.elim (v t) (star (v t))) G) z := by
  have hc (i : Fin 3) : AnalyticAt ℝ (fun t => v t i) z :=
    (((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).analyticAt _).comp ha).restrictScalars
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    apply AnalyticAt.mul hp
    cases i with
    | inl j => exact hc j
    | inr j => exact (Complex.conjCLE.analyticAt _).comp (hc j)

/-- One member of a countable cover by mixed-polynomial zero sets
vanishes on the entire disc germ. -/
theorem baire_disc (v : ℂ → Vec) (ha : AnalyticAt ℂ v 0)
    (G : ℕ → MvPolynomial (Fin 3 ⊕ Fin 3) ℂ)
    (hcover : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ i, eval (Sum.elim (v z) (star (v z))) (G i) = 0) :
    ∃ i, ∀ᶠ z in 𝓝 (0 : ℂ), eval (Sum.elim (v z) (star (v z))) (G i) = 0 := by
  let f := fun (i : ℕ) (z : ℂ) => eval (Sum.elim (v z) (star (v z))) (G i)
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (ha.eventually_analyticAt.and hcover)
  have han (i : ℕ) : AnalyticOnNhd ℝ (f i) (closedBall 0 r) :=
    fun _ hz => real_analytic_along_disc (h hz).1 (G i)
  let S := fun i : ℕ => (closedBall (0 : ℂ) r ∩ (f i) ⁻¹' {0}) ∪ (ball 0 r)ᶜ
  have hcl (i : ℕ) : IsClosed (S i) :=
    ((han i).continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall
      isClosed_singleton).union isOpen_ball.isClosed_compl
  have hall : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · have hc := ball_subset_closedBall hz
      obtain ⟨i,hi⟩ := (h hc).2
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨hc,hi⟩⟩
    · exact mem_iUnion.mpr ⟨0,Or.inr hz⟩
  have hd := dense_iUnion_interior_of_closed hcl hall
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (hd (0 : ℂ)) _ isOpen_ball (mem_ball_self hr)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
  have he : f i =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz, mem_interior_iff_mem_nhds.mp hi] with w hw hw'
    exact (hw'.resolve_right (not_not.mpr hw)).2
  have heq := (han i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall (0 : ℂ) r).isPreconnected (ball_subset_closedBall hz) he
  exact ⟨i, (eventually_mem_set.mpr (closedBall_mem_nhds (0 : ℂ) hr)).mono fun _ hw => heq hw⟩

end Levi.CP2
