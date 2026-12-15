import Levi.JetCoefficient
import Levi.JetRadius
import Mathlib.Analysis.Complex.Liouville

/-!
# From formal compatibility to bounds for the actual Taylor coefficients

The estimates below use the coordinate bounds in (7.5) and a single
formal compatibility law for each change of chart. The derivative bounds,
the identities for truncated compositions, (7.7), and the control of
coefficients at every moving center in (7.8) are derived here.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Metric Topology

/-- Bounds and formal transitions on the circles of the centered charts. -/
structure FormalCharts (ι : Type*) (g : ι → ℕ → ℂ → ℂ) (R : ℝ) where
  hR : 0 < R
  γ : ℝ
  d : ℝ
  e : ℝ
  C₀ : ℝ
  C₁ : ℝ
  hγ : 0 ≤ γ
  contraction : γ < 1
  hd : 0 < d
  he : 0 < e
  hC₀ : 0 ≤ C₀
  zero : ∀ i, ∀ z ∈ closedBall (0 : ℂ) R, g i 0 z = 0
  hol : ∀ i n, ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (g i n) z
  bounded : ∀ n, ∃ A : ℝ, ∀ i, ∀ z ∈ closedBall (0 : ℂ) R, ‖g i n z‖ ≤ A
  change : ∀ i, ∀ z ∈ sphere (0 : ℂ) R,
    ∃ (p : ι) (Z Y : ℂ → ℂ) (Φ : ℂ × ℂ → ℂ),
      (∀ y : ℂ, ‖y‖ ≤ d →
        DifferentiableAt ℂ Z y ∧ DifferentiableAt ℂ Y y ∧
        ‖Z y‖ ≤ C₀ * ‖y‖ ∧ ‖Y y‖ ≤ γ * ‖y‖ + C₀ * ‖y‖ ^ 2) ∧
      (∀ y v : ℂ, ‖y‖ ≤ d → ‖v‖ ≤ e → DifferentiableAt ℂ Φ (y,v) ∧ ‖Φ (y,v)‖ ≤ C₁) ∧
      Nonempty (Change.Compatible (fun n => g i n z) (g p) Z Y Φ)

/-- Data at moving centers, without a contraction in the vertical variable. -/
structure FormalRecenter (ι κ : Type*) (g : ι → ℕ → ℂ → ℂ) (b : κ → ℕ → ℂ) where
  d : ℝ
  e : ℝ
  C₀ : ℝ
  C₁ : ℝ
  hd : 0 < d
  he : 0 < e
  hC₀ : 0 ≤ C₀
  hC₁ : 0 < C₁
  change : ∀ k, ∃ (p : ι) (Z Y : ℂ → ℂ) (Φ : ℂ × ℂ → ℂ),
    (∀ y : ℂ, ‖y‖ ≤ d →
      DifferentiableAt ℂ Z y ∧ DifferentiableAt ℂ Y y ∧
      ‖Z y‖ ≤ C₀ * ‖y‖ ∧ ‖Y y‖ ≤ C₀ * ‖y‖) ∧
    (∀ y v : ℂ, ‖y‖ ≤ d → ‖v‖ ≤ e → DifferentiableAt ℂ Φ (y,v) ∧ ‖Φ (y,v)‖ ≤ C₁) ∧
    Nonempty (Change.Compatible (b k) (g p) Z Y Φ)

variable {ι κ : Type*} {g : ι → ℕ → ℂ → ℂ} {R : ℝ} {b : κ → ℕ → ℂ}

theorem vertical_derivative_bound {d γ C : ℝ} {Y : ℂ → ℂ}
    (hd : 0 < d) (hy : DifferentiableAt ℂ Y 0) (h0 : Y 0 = 0)
    (h : ∀ y : ℂ, ‖y‖ ≤ d → ‖Y y‖ ≤ γ * ‖y‖ + C * ‖y‖ ^ 2) :
    ‖deriv Y 0‖ ≤ γ := by
  have ht : Tendsto (fun y : ℂ => γ + C * ‖y‖) (𝓝[≠] 0) (𝓝 γ) := by
    have hc : Continuous (fun y : ℂ => γ + C * ‖y‖) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  apply le_of_tendsto_of_tendsto hy.hasDerivAt.tendsto_slope_zero.norm ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hd)] with y hne hmem
  rw [zero_add,h0,sub_zero,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hne)]
  exact (h y (mem_ball_zero_iff.mp hmem).le).trans_eq (by ring)

theorem slope_derivative_bound {e C : ℝ} {Φ : ℂ × ℂ → ℂ} (he : 0 < e)
    (h : ∀ v : ℂ, ‖v‖ ≤ e → DifferentiableAt ℂ Φ (0,v) ∧ ‖Φ (0,v)‖ ≤ C) :
    ‖deriv (fun v : ℂ => Φ (0,v)) 0‖ ≤ C / e := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he
  · apply DifferentiableOn.diffContOnCl_ball _ (Subset.refl _)
    intro v hv
    exact ((h v (mem_closedBall_zero_iff.mp hv)).1.comp v
      ((differentiableAt_const (0:ℂ)).prodMk differentiableAt_id)).differentiableWithinAt
  · exact fun v hv => (h v (mem_sphere_zero_iff_norm.mp hv).le).2

def ChartSystem.ofCompatible (S : FormalCharts ι g R) : ChartSystem ι g R where
  hR := S.hR
  γ := S.γ
  d := S.d
  e := S.e
  C₀ := S.C₀
  C₁ := S.C₁
  C₂ := S.C₁ / S.e
  hγ := S.hγ
  contraction := S.contraction
  hd := S.hd
  he := S.he
  hC₀ := S.hC₀
  zero := S.zero
  hol := S.hol
  bounded := S.bounded
  change := by
    intro i z hz
    obtain ⟨p,Z,Y,Φ,hc,hΦ,⟨H⟩⟩ := S.change i z hz
    have h0 : ‖(0:ℂ)‖ ≤ S.d := by simpa using S.hd.le
    exact ⟨p,Z,Y,Φ,hc,hΦ,slope_derivative_bound S.he (fun v => hΦ 0 v h0),
      vertical_derivative_bound S.hd (hc 0 h0).2.1 H.y0 (fun y hy => (hc y hy).2.2.2),
      fun n _ => H.coefficient n⟩

def Recenter.ofCompatible (S : FormalRecenter ι κ g b) (R : ℝ) : Recenter ι κ g R b where
  d := S.d
  e := S.e
  C₀ := S.C₀
  C₁ := S.C₁
  hd := S.hd
  he := S.he
  hC₀ := S.hC₀
  hC₁ := S.hC₁
  change := by
    intro k
    obtain ⟨p,Z,Y,Φ,hc,hΦ,⟨H⟩⟩ := S.change k
    exact ⟨p,Z,Y,Φ,hc,hΦ,fun n => H.included_coefficient (Nat.lt_succ_self n)⟩

/-- Lemma 7.2 with the hypotheses on charts stated before (7.6). -/
theorem FormalCharts.radius [Nonempty ι] (S : FormalCharts ι g R) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) R,
      (∀ n, ‖g i n z‖ * r^n ≤ B) ∧
      ∀ w : ℂ, ‖w‖ < r →
        AnalyticAt ℂ (fun w : ℂ => ∑' n, g i n z * w^n) w ∧
        HasSum (fun n => g i n z * w^n) (∑' n, g i n z * w^n) :=
  (ChartSystem.ofCompatible S).radius

/-- Uniform estimate (7.8) at moving centers. -/
theorem FormalRecenter.bound [Nonempty ι] (S : FormalCharts ι g R) (H : FormalRecenter ι κ g b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ k n, ‖b k n‖ * δ^n ≤ C :=
  Recenter.bound (ChartSystem.ofCompatible S) (Recenter.ofCompatible H R)

end Levi.Jets
