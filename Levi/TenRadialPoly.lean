import Levi.TenDefs
import Levi.TenRadialLimit

/-!
# Radial derivatives, homogeneity, and polynomial interpolation

We use a divided difference to carry polynomial dependence at interpolation
nodes through the induction, as in Levi.EntirePolynomial. The needed growth
at infinity now comes from homogeneity and holomorphy on each complex line.
-/
noncomputable section
namespace Levi.CP2.Ten.Radial
open Set Filter Topology Metric

private theorem scaling (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t => g (c*t)) 0 = c^n * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    have hc : AnalyticAt ℂ (fun t : ℂ => c*t) 0 := analyticAt_const.mul analyticAt_id
    have ht : Tendsto (fun t : ℂ => c*t) (𝓝 0) (𝓝 0) :=
      by simpa only [mul_zero] using hc.continuousAt.tendsto
    have hd : deriv (fun t => g (c*t)) =ᶠ[𝓝 0] fun t => c * deriv g (c*t) := by
      filter_upwards [ht.eventually hg.eventually_analyticAt] with t h
      have h' := h.differentiableAt.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul c)
      simpa only [Function.comp_def,mul_one,mul_comm] using h'.deriv
    have ha : AnalyticAt ℂ (fun t => deriv g (c*t)) 0 :=
      (show AnalyticAt ℂ (deriv g) (c*0) by rw [mul_zero]; exact hg.deriv).comp
        (f := fun t => c*t) hc
    rw [hd.iteratedDeriv_eq n,iteratedDeriv_const_mul ha.contDiffAt,ih _ hg.deriv,pow_succ']
    ring

def D (f : D₂ → ℂ) (n : ℕ) (x : D₂) :=
  iteratedDeriv n (fun t : ℂ => f (t • x)) 0

variable {f : D₂ → ℂ} (hf : ∀ᶠ z in 𝓝 (0:D₂), DifferentiableAt ℂ f z)
include hf

theorem homogeneous (n : ℕ) (c : ℂ) (x : D₂) : D f n (c • x) = c^n * D f n x := by
  have ht : Tendsto (fun t : ℂ => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (show Continuous (fun t : ℂ => t • x) by fun_prop).tendsto 0
  have hd : ∀ᶠ t in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun t : ℂ => f (t • x)) t := by
    filter_upwards [ht.eventually hf] with t h
    exact h.comp t (differentiableAt_id.smul_const x)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hd
  have ha : AnalyticAt ℂ (fun t : ℂ => f (t • x)) 0 :=
    DifferentiableOn.analyticAt (s := ball (0:ℂ) r)
      (fun _ ht' => (hR ht').differentiableWithinAt) (ball_mem_nhds _ hr)
  unfold D
  simpa only [mul_smul,smul_comm c] using scaling _ ha c n

theorem linewise (n : ℕ) (a b : D₂) :
    Differentiable ℂ (fun z : ℂ => D f n (z • a + b)) := by
  intro x
  let F := fun z t : ℂ => f (t • (z • a + b))
  let T := fun p : ℂ × ℂ => p.2 • (p.1 • a + b)
  have ht : Continuous T := by unfold T; fun_prop
  have h0 : Tendsto T (𝓝 (x,0)) (𝓝 0) := by
    simpa only [T,zero_smul] using ht.tendsto (x,0)
  have hr : ∀ᶠ p in 𝓝 (x,0), Regular F p := by
    filter_upwards [h0.eventually hf] with p hp
    exact ⟨hp.continuousAt.comp (f := T) ht.continuousAt,
      hp.comp p.2 (f := fun t : ℂ => t • (p.1 • a + b)) (by fun_prop),
      hp.comp p.1 (f := fun z : ℂ => p.2 • (z • a + b)) (by fun_prop)⟩
  exact (iterated_regular hr n).self_of_nhds.2.2

omit hf
end Levi.CP2.Ten.Radial
