import Levi.TenMinor
import Levi.TenRadial
import Levi.TenPolynomial

/-!
# Detection of rationality by dilations

If a polynomial grid times f(tz) cannot be adjoined to a fixed finite
independent family for t in an open set, there is a dependence with
coefficients analytic in t, all the way to t = 0. Its fixed-family side
has polynomial Taylor coefficients. Since it lies in a fixed finite
dimensional space, its values are polynomial too.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

open DiscCover
variable {I : Type} [Fintype I] {r : ℝ} {f : D₂ → ℂ} {n : ℕ}

def Independent (r : ℝ) (g : I → D₂ → ℂ) : Prop :=
  ∀ a : I → ℂ, (∀ z ∈ ball (0:D₂) r, ∑ i, a i * g i z = 0) → ∀ i, a i = 0

def RationalOn (r : ℝ) (f : D₂ → ℂ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s ≤ 2*r ∧ ∃ p q, Poly p ∧ Poly q ∧
    (∀ z ∈ ball (0:D₂) s, p z = f z * q z) ∧ ∃ z ∈ ball (0:D₂) s, q z ≠ 0

theorem smul_disk (hr : 0 < r) {z : D₂} (hz : z ∈ ball (0:D₂) r)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) 2) : t • z ∈ ball (0:D₂) (2*r) := by
  rw [mem_ball_zero_iff,norm_smul]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp ht) hr)

theorem rational_of_dilate (hr : 0 < r) {p q : D₂ → ℂ} {t : ℂ}
    (ht : t ∈ ball (0:ℂ) 2) (ht' : t ≠ 0) (hp : Poly p) (hq : Poly q)
    (he : ∀ z ∈ ball (0:D₂) r, p z = f (t • z) * q z)
    (hn : ∃ z ∈ ball (0:D₂) r, q z ≠ 0) : RationalOn r f := by
  have ht0 := norm_pos_iff.mpr ht'
  refine ⟨‖t‖ * r,mul_pos ht0 hr,
    mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le hr.le,
    _,_,hp.dilate t⁻¹,hq.dilate t⁻¹,?_,?_⟩
  · intro z hz
    have hu : t⁻¹ • z ∈ ball (0:D₂) r := by
      rw [mem_ball_zero_iff,norm_smul,norm_inv,inv_mul_lt_iff₀ ht0]
      exact mem_ball_zero_iff.mp hz
    simpa only [smul_inv_smul₀ ht'] using he _ hu
  · obtain ⟨z,hz,hq'⟩ := hn
    exact ⟨t • z,mem_ball_zero_iff.mpr (by
      rw [norm_smul]; exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) ht0),
      by simpa only [inv_smul_smul₀ ht'] using hq'⟩

theorem radial_analytic (hr : 0 < r) (hf : ∀ z ∈ ball (0:D₂) (2*r), DifferentiableAt ℂ f z)
    {z} (hz : z ∈ ball (0:D₂) r) :
    AnalyticOnNhd ℂ (fun t : ℂ => f (t • z)) (ball 0 2) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro t ht
  exact ((hf _ (smul_disk hr hz ht)).comp t (f := fun a : ℂ => a • z)
    (differentiableAt_id.smul (differentiableAt_const _))).differentiableWithinAt

theorem radial_taylor (hf : ∀ᶠ z in 𝓝 (0:D₂), DifferentiableAt ℂ f z) :
    TaylorPoly (fun z t => f (t • z)) := by
  refine ⟨fun z => ?_,radial_poly hf⟩
  have ht : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul continuous_const : Continuous (fun t : ℂ => t • z)).tendsto 0
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ht.eventually hf] with t h
  exact h.comp t (f := fun a : ℂ => a • z) (differentiableAt_id.smul (differentiableAt_const _))

private theorem derivative_sum (g : I → ℂ) (a : I → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (k : ℕ) :
    iteratedDeriv k (fun t => ∑ i, a i t * g i) 0 =
      ∑ i, iteratedDeriv k (a i) 0 * g i := by
  classical
  have hc (s : Finset I) : AnalyticAt ℂ (fun t => ∑ i ∈ s, a i t * g i) 0 := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]; exact ((ha i).mul analyticAt_const).add ih
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using (iteratedDeriv_const_mul (n := k) (x := (0:ℂ))
      (contDiffAt_const (c := (1:ℂ))) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have he := iteratedDeriv_add (n := k)
      ((ha i).mul (analyticAt_const (v := g i))).contDiffAt (hc s).contDiffAt
    refine he.trans (congrArg₂ (· + ·) ?_ ih)
    simpa only [mul_comm (g i)] using iteratedDeriv_const_mul (n := k) (ha i).contDiffAt (g i)

theorem polynomial_values (g : I → D₂ → ℂ) (a : I → ℂ → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 2))
    {H : D₂ → ℂ → ℂ} (hH : TaylorPoly H)
    (he : ∀ z ∈ ball (0:D₂) r, ∀ t ∈ ball (0:ℂ) 2, ∑ i, a i t * g i z = H z t)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) 2) :
    ∃ p, Poly p ∧ ∀ z ∈ ball (0:D₂) r, p z = H z t := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have hc (k : ℕ) : (fun z : ↥(ball (0:D₂) r) => ∑ i, iteratedDeriv k (a i) 0 * g i z.val)
      ∈ polySpace r := by
    refine ⟨_,hH.coeff k,?_⟩
    rintro ⟨z,hz⟩
    have hg : (fun t => ∑ i, a i t * g i z) =ᶠ[𝓝 0] H z :=
      (isOpen_ball.eventually_mem h0).mono (he z hz)
    exact ((hg.iteratedDeriv_eq k).symm.trans
      (derivative_sum (fun i => g i z) a (fun i => ha i _ h0) k))
  obtain ⟨p,hp,hu⟩ := poly_identity (polySpace r) (fun i z => g i z.val) a ha hc t ht
  exact ⟨p,hp,fun z hz => (hu ⟨z,hz⟩).trans (he z hz t ht)⟩

end Levi.CP2.Ten
