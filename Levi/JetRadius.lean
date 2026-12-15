import Levi.Jets

/-!
# Chart estimates for Lemma 7.2

The geometric assumptions are the bounds for each fixed order, the
transition maps on uniform disks (7.5) and the coefficient identity (7.6).
The finite substitution is formed explicitly. The scaled radius, the
majorant, the control of the image of the enlarged disk, the Cauchy
estimate and the induction are consequences, not input data.
-/

noncomputable section
namespace Levi.Jets
open Set Filter Metric
open scoped Topology

/-- Finite substitution in (7.6). The term at index zero vanishes for
the centered coefficients. -/
def truncated (g : ℕ → ℂ → ℂ) (Z Y : ℂ → ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, g j (Z y) * Y y ^ j

/-- The coordinate changes and slope functions need only exist at the
circle points used in the maximum principle. The constants are uniform
over centers, whereas the bound for a fixed order may depend on the order. -/
structure ChartSystem (ι : Type*) (g : ι → ℕ → ℂ → ℂ) (R : ℝ) where
  hR : 0 < R
  γ : ℝ
  d : ℝ
  e : ℝ
  C₀ : ℝ
  C₁ : ℝ
  C₂ : ℝ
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
      ‖deriv (fun v : ℂ => Φ (0,v)) 0‖ ≤ C₂ ∧ ‖deriv Y 0‖ ≤ γ ∧
      ∀ n : ℕ, 0 < n → ∃ c : ℕ → ℂ,
        HasFPowerSeriesAt (fun y => Φ (y, truncated (g p) Z Y n y))
          (FormalMultilinearSeries.ofScalars ℂ c) 0 ∧
        g i n z = c n + deriv (fun v : ℂ => Φ (0,v)) 0 * deriv Y 0 ^ n * g p n 0

variable {ι : Type*} {g : ι → ℕ → ℂ → ℂ} {R : ℝ}

/-- Select the enlargement by a factor 1/a and the contraction τ on the
enlarged disk, uniformly over all sufficiently small radii. -/
private theorem disk_scales {γ d C : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (hC : 0 ≤ C) :
    ∃ a τ T : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ τ ∧ τ < 1 ∧ 0 < T ∧
      ∀ r : ℝ, 0 < r → r < T → ∀ y : ℂ, ‖y‖ ≤ r/a →
        ‖y‖ ≤ d ∧ C * ‖y‖ ≤ R ∧ γ * ‖y‖ + C * ‖y‖ ^ 2 ≤ r * τ := by
  obtain ⟨a,hγa,ha'⟩ := exists_between hγ'
  have ha := hγ.trans_lt hγa
  obtain ⟨τ,ht,hτ'⟩ := exists_between ((div_lt_one ha).mpr hγa)
  have hτ := (div_nonneg hγ ha.le).trans ht.le
  have hm : γ < τ*a := (div_lt_iff₀ ha).mp ht
  have h1 : Tendsto (fun r : ℝ => r/a) (𝓝 0) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const a
  have h2 : Tendsto (fun r : ℝ => C * (r/a)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using h1.const_mul C
  have h3 : Tendsto (fun r : ℝ => γ + C * (r/a)) (𝓝 0) (𝓝 γ) := by
    simpa only [add_zero] using h2.const_add γ
  obtain ⟨T,hT,hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((h1.eventually_lt_const hd).and ((h2.eventually_lt_const hR).and (h3.eventually_lt_const hm)))
  refine ⟨a,τ,T,ha,ha',hτ,hτ',hT,?_⟩
  intro r hr hrT y hy
  obtain ⟨h₁,h₂,h₃⟩ := hsmall (show dist r 0 < T by
    rwa [Real.dist_eq,sub_zero,abs_of_pos hr])
  have hc := mul_le_mul_of_nonneg_left hy hC
  refine ⟨hy.trans h₁.le,hc.trans h₂.le,?_⟩
  calc
    _ = (γ + C * ‖y‖) * ‖y‖ := by ring
    _ ≤ (τ*a) * (r/a) := mul_le_mul ((add_le_add le_rfl hc).trans h₃.le)
      hy (norm_nonneg _) (mul_nonneg hτ ha.le)
    _ = r * τ := by rw [mul_assoc,mul_div_cancel₀ _ ha.ne',mul_comm]

/-- Use a slightly smaller majorant than required in Lemma 7.2. Even
including a possible constant term, the geometric sum fits in the bidisk. -/
theorem truncated_bound {g : ℕ → ℂ → ℂ} {Z Y : ℂ → ℂ} {y : ℂ}
    {n : ℕ} {r τ e : ℝ} (he : 0 < e) (hτ : 0 ≤ τ) (hy : ‖Y y‖ ≤ r * τ)
    (hj : ∀ j < n, ‖g j (Z y)‖ * r^j ≤ e * (1-τ)) :
    ‖truncated g Z Y n y‖ ≤ e := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, (e * (1-τ)) * τ^j := by
      refine Finset.sum_le_sum fun j h => ?_
      rw [norm_mul,norm_pow]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy j)
        (norm_nonneg _)).trans
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hj _ (Finset.mem_range.mp h)) (pow_nonneg hτ _)
    _ = e * (1-τ^n) := by
      rw [← Finset.mul_sum, mul_assoc, mul_comm (1-τ), geom_sum_mul_neg]
    _ ≤ e := mul_le_of_le_one_right he.le (sub_le_self _ (pow_nonneg hτ _))

/-- The supremum used in (7.7) over centers and over the closed plaque disk. -/
def chartSup (g : ι → ℕ → ℂ → ℂ) (R : ℝ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ i, ∃ z ∈ closedBall (0 : ℂ) R, x = ‖g i n z‖}

namespace ChartSystem
variable [Nonempty ι] (h : ChartSystem ι g R)

include h in
theorem isLUB (n : ℕ) :
    IsLUB {x : ℝ | ∃ i, ∃ z ∈ closedBall (0 : ℂ) R, x = ‖g i n z‖} (chartSup g R n) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨A,hA⟩ := h.bounded n
  apply isLUB_csSup
  · exact ⟨_,i,0,mem_closedBall_self h.hR.le,rfl⟩
  · refine ⟨A,?_⟩
    rintro _ ⟨j,z,hz,rfl⟩
    exact hA j z hz

include h in
theorem radius :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) R,
      (∀ n, ‖g i n z‖ * r^n ≤ B) ∧
      ∀ w : ℂ, ‖w‖ < r →
        AnalyticAt ℂ (fun w : ℂ => ∑' n, g i n z * w^n) w ∧
        HasSum (fun n => g i n z * w^n) (∑' n, g i n z * w^n) := by
  obtain ⟨a,τ,T,ha,ha',hτ,hτ',hT,hsmall⟩ :=
    disk_scales h.hR h.hd h.hγ h.contraction h.hC₀
  let B := h.e * (1-τ)
  have hB : 0 < B := mul_pos h.he (sub_pos.mpr hτ')
  have hS : ∀ n, 0 ≤ chartSup g R n := by
    intro n
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (norm_nonneg _).trans ((h.isLUB n).1 ⟨i,0,mem_closedBall_self h.hR.le,rfl⟩)
  have h0 : chartSup g R 0 ≤ B := by
    apply (h.isLUB 0).2
    rintro _ ⟨i,z,hz,rfl⟩
    rw [h.zero i z hz,norm_zero]
    exact hB.le
  have hhol : ∀ i n, DiffContOnCl ℂ (g i n) (ball 0 R) := by
    intro i n
    exact DifferentiableOn.diffContOnCl_ball
      (fun z hz => (h.hol i n z hz).differentiableWithinAt) (Subset.refl _)
  suffices H : ∃ r : ℝ, 0 < r ∧ r < T ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) R,
      (∀ n, ‖g i n z‖ * r^n ≤ B) ∧
      ∀ w : ℂ, ‖w‖ < r →
        AnalyticAt ℂ (fun w : ℂ => ∑' n, g i n z * w^n) w ∧
        HasSum (fun n => g i n z * w^n) (∑' n, g i n z * w^n) by
    obtain ⟨r,hr,_,hall⟩ := H
    exact ⟨B,r,hB,hr,hall⟩
  apply analytic_from_charts (C := h.C₁) (D := h.C₂) h.hR le_rfl
    hB hT ha ha' h.hγ h.contraction hS h0 hhol h.isLUB
  intro r hr hrT n hn ih i z hz
  obtain ⟨p,Z,Y,Φ,hcoord,hΦ,hD,hY,hjet⟩ := h.change i z hz
  obtain ⟨c,hc,hid⟩ := hjet n hn
  let U := truncated (g p) Z Y n
  let F := fun y => Φ (y,U y)
  have hctrl (y : ℂ) (hy : ‖y‖ ≤ r/a) : DifferentiableAt ℂ F y ∧ ‖F y‖ ≤ h.C₁ := by
    obtain ⟨hd,hR',ht⟩ := hsmall r hr hrT y hy
    obtain ⟨hZ',hY',hZl,hYl⟩ := hcoord y hd
    have hz' : Z y ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (hZl.trans hR')
    have hub : ‖U y‖ ≤ h.e := by
      apply truncated_bound h.he hτ (hYl.trans ht)
      intro j hj
      exact (mul_le_mul_of_nonneg_right ((h.isLUB j).1 ⟨p,Z y,hz',rfl⟩)
        (pow_nonneg hr.le _)).trans (ih j hj)
    have hdiff : DifferentiableAt ℂ U y := by
      unfold U truncated
      apply DifferentiableAt.sum
      intro j _
      exact ((h.hol p j (Z y) hz').comp y hZ').mul (hY'.pow j)
    obtain ⟨hfd,hfl⟩ := hΦ y (U y) hd hub
    exact ⟨hfd.comp y (differentiableAt_id.prodMk hdiff),hfl⟩
  refine ⟨F,c,deriv (fun v : ℂ => Φ (0,v)) 0,deriv Y 0,g p n 0,?_,hc,?_,hD,hY,
    (h.isLUB n).1 ⟨p,0,mem_closedBall_self h.hR.le,rfl⟩,hid⟩
  · exact DifferentiableOn.diffContOnCl_ball
      (fun y hy => (hctrl y (mem_closedBall_zero_iff.mp hy)).1.differentiableWithinAt)
      (Subset.refl _)
  · intro y hy
    exact (hctrl y (mem_sphere_zero_iff_norm.mp hy).le).2

end ChartSystem
end Levi.Jets

namespace Levi.Jets
open Set Metric

/-- Finite jets at arbitrary (possibly noncentral) points. The chart
center p and its return map are allowed to depend on k. For order n
only the finite sum through n is used. The coefficient relation is the
formal compatibility of the two jets at that point. -/
structure Recenter (ι κ : Type*) (g : ι → ℕ → ℂ → ℂ) (R : ℝ) (b : κ → ℕ → ℂ) where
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
    ∀ n, ∃ c : ℕ → ℂ,
      HasFPowerSeriesAt (fun y => Φ (y, truncated (g p) Z Y (n+1) y))
        (FormalMultilinearSeries.ofScalars ℂ c) 0 ∧ b k n = c n

variable {ι κ : Type*} {g : ι → ℕ → ℂ → ℂ} {R : ℝ} {b : κ → ℕ → ℂ}

/-- No constant term means one can make the finite sum uniformly small
at every order by decreasing the bound on the vertical coordinate. -/
theorem truncated_bound_centered {g : ℕ → ℂ → ℂ} {Z Y : ℂ → ℂ} {y : ℂ}
    {r τ e B : ℝ} (he : 0 < e) (hτ : 0 ≤ τ) (hy : ‖Y y‖ ≤ r * τ)
    (hB : B * τ ≤ e * (1 - τ)) (hz : g 0 (Z y) = 0)
    (hj : ∀ j, ‖g j (Z y)‖ * r^j ≤ B) (n : ℕ) :
    ‖truncated g Z Y (n+1) y‖ ≤ e := by
  unfold truncated
  rw [Finset.sum_range_succ',hz,zero_mul,add_zero]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, (e * (1-τ)) * τ^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,norm_pow]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy (j+1))
        (norm_nonneg _)).trans
      rw [mul_pow,← mul_assoc,pow_succ' τ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hj (j+1)) hτ).trans hB) (pow_nonneg hτ _)
    _ = e * (1-τ^n) := by
      rw [← Finset.mul_sum, mul_assoc, mul_comm (1-τ), geom_sum_mul_neg]
    _ ≤ e := mul_le_of_le_one_right he.le (sub_le_self _ (pow_nonneg hτ _))

/-- Estimate (7.8) on any family of recentered disks, derived via Cauchy
applied to the bounded finite composition of degree n at each order n.
This avoids differentiating a limit of two-variable functions. -/
theorem Recenter.bound [Nonempty ι] (h : ChartSystem ι g R) (H : Recenter ι κ g R b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ k n, ‖b k n‖ * δ^n ≤ C := by
  obtain ⟨B,r,hB,hr,hall⟩ := h.radius
  let τ := H.e / (B + H.e)
  have hτ : 0 < τ := div_pos H.he (add_pos hB H.he)
  have hb : B * τ ≤ H.e * (1 - τ) := by
    have ht : (B + H.e) * τ = H.e := mul_div_cancel₀ _ (add_pos hB H.he).ne'
    linarith
  have hc := H.hC₀
  let δ := min H.d (min R (r * τ) / (H.C₀ + 1))
  have hδ : 0 < δ := lt_min H.hd (div_pos (lt_min h.hR (mul_pos hr hτ)) (by positivity))
  refine ⟨δ,H.C₁,hδ,H.hC₁,?_⟩
  intro k n
  obtain ⟨p,Z,Y,Φ,hcoord,hΦ,hjet⟩ := H.change k
  obtain ⟨c,hc',heq⟩ := hjet n
  let U := truncated (g p) Z Y (n+1)
  let F := fun y => Φ (y,U y)
  have hctrl (y : ℂ) (hy : ‖y‖ ≤ δ) : DifferentiableAt ℂ F y ∧ ‖F y‖ ≤ H.C₁ := by
    have hd : ‖y‖ ≤ H.d := hy.trans (min_le_left _ _)
    have hm : H.C₀ * ‖y‖ ≤ min R (r * τ) := by
      have hm' := (le_div_iff₀' (show 0 < H.C₀ + 1 by positivity)).mp
        (hy.trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg y)).trans hm'
    obtain ⟨hZ',hY',hZl,hYl⟩ := hcoord y hd
    have hz : Z y ∈ closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (hZl.trans (hm.trans (min_le_left _ _)))
    have hub : ‖U y‖ ≤ H.e :=
      truncated_bound_centered H.he hτ.le (hYl.trans (hm.trans (min_le_right _ _)))
        hb (h.zero p (Z y) hz) (hall p (Z y) hz).1 n
    have hdiff : DifferentiableAt ℂ U y := by
      unfold U truncated
      apply DifferentiableAt.sum
      intro j _
      exact ((h.hol p j (Z y) hz).comp y hZ').mul (hY'.pow j)
    obtain ⟨hfd,hfl⟩ := hΦ y (U y) hd hub
    exact ⟨hfd.comp y (differentiableAt_id.prodMk hdiff),hfl⟩
  have hf : DiffContOnCl ℂ F (ball 0 (δ/1)) := by
    rw [div_one]
    exact DifferentiableOn.diffContOnCl_ball
      (fun y hy => (hctrl y (mem_closedBall_zero_iff.mp hy)).1.differentiableWithinAt)
      (Subset.refl _)
  have hs : ∀ y ∈ sphere (0 : ℂ) (δ/1), ‖F y‖ ≤ H.C₁ := by
    rw [div_one]
    exact fun y hy => (hctrl y (mem_sphere_zero_iff_norm.mp hy).le).2
  rw [heq]
  simpa only [one_pow,mul_one] using scaled_cauchy hδ zero_lt_one hf hc' hs n

end Levi.Jets
