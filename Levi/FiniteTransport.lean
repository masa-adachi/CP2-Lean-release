import Levi.JetRadius

/-!
# Finite Taylor contact under a genuine change of smooth graphs

The estimates here require bounds for a single fixed order at a time.
They justify the formal coefficient comparison on a real transversal
without assuming holomorphic dependence on its real parameter.
-/

noncomputable section
namespace Levi.Jets
open Metric Set Filter Asymptotics Topology

/-- For this finite-order estimate only b at index n+1 needs a bound. -/
theorem Transport.finite_remainder {f v : ℝ → ℂ} {b : ℕ → ℝ → ℂ}
    {t ε V C : ℝ} (h : Transport (ball 0 ε) f v b) (ht : ‖t‖ < ε)
    (n : ℕ) (hV : ∀ r ∈ ball (0:ℝ) ε, ‖v r‖ ≤ V)
    (hb : ∀ r ∈ ball (0:ℝ) ε, ‖b (n+1) r‖ ≤ C) :
    ‖b 0 t - (∑ j ∈ Finset.range (n+1), b j 0 * (f t - f 0)^j)‖ ≤
      (((n+1 : ℕ) : ℝ) * V * C * (2*V)^n) * ‖t‖^(n+1) := by
  let s := closedBall (0:ℝ) ‖t‖
  have hs : s ⊆ ball 0 ε := closedBall_subset_ball ht
  have ht' : t ∈ s := mem_closedBall_zero_iff.mpr le_rfl
  have h0 : (0:ℝ) ∈ s := mem_closedBall_self (norm_nonneg _)
  have hV0 := (norm_nonneg _).trans (hV 0 (hs h0))
  have hC0 := (norm_nonneg _).trans (hb 0 (hs h0))
  have hcv : Convex ℝ s := convex_closedBall _ _
  have hft (u : ℝ) (hu : u ∈ s) : ‖f t - f u‖ ≤ 2*V*‖t‖ := by
    have hu' := mem_closedBall_zero_iff.mp hu
    have hdiff := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (h r (hs hr)).1.hasDerivWithinAt) (fun r hr => hV r (hs hr)) hu ht'
    apply hdiff.trans
    have hnorm : ‖t-u‖ ≤ 2*‖t‖ := by linarith [norm_sub_le t u]
    exact (mul_le_mul_of_nonneg_left hnorm hV0).trans_eq (by ring)
  have hpoly : movingPoly f b (f t) n t = b 0 t := by
    unfold movingPoly
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))]
    · simp
    · intro j _ hj
      rw [sub_self,zero_pow hj,mul_zero]
  have hbound (r : ℝ) (hr : r ∈ s) :
      ‖((n+1 : ℕ) : ℂ) * v r * b (n+1) r * (f t - f r)^n‖ ≤
      ((n+1 : ℕ) : ℝ) * V * C * (2*V*‖t‖)^n := by
    simp only [norm_mul,norm_pow,RCLike.norm_natCast]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hV r (hs hr)) (by positivity))
      (hb r (hs hr)) (norm_nonneg _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (hft r hr) n) (by positivity) (by positivity)
  have he := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (h.derivative (hs hr) (f t) n).hasDerivWithinAt) hbound h0 ht'
  rw [hpoly,sub_zero,mul_pow (2*V)] at he
  exact he.trans_eq (by ring)

/-- A smooth graph described via the first-order transport law. The
index z can be fixed or vary with the transverse parameter. -/
structure FiniteGraph where
  f : ℂ → ℝ → ℂ
  v : ℂ → ℝ → ℂ
  b : ℕ → ℂ → ℝ → ℂ
  R : ℝ
  ε : ℝ
  V : ℝ
  C : ℕ → ℝ
  hR : 0 < R
  hε : 0 < ε
  jets : ∀ z ∈ ball (0:ℂ) R, Transport (ball (0:ℝ) ε) (f z) (v z) (fun j => b j z)
  speed : ∀ z ∈ ball (0:ℂ) R, ∀ t ∈ ball (0:ℝ) ε, ‖v z t‖ ≤ V
  fixed : ∀ n, ∀ z ∈ ball (0:ℂ) R, ∀ t ∈ ball (0:ℝ) ε, ‖b n z t‖ ≤ C n

theorem FiniteGraph.remainder (G : FiniteGraph) {z : ℝ → ℂ} {s : ℝ → ℝ}
    (hz : Tendsto z (𝓝 0) (𝓝 0)) (hs : Tendsto s (𝓝 0) (𝓝 0))
    (n : ℕ) :
    (fun t => G.b 0 (z t) (s t) -
      ∑ j ∈ Finset.range (n+1), G.b j (z t) 0 * (G.f (z t) (s t) - G.f (z t) 0)^j)
      =O[𝓝 (0:ℝ)] (fun t => ‖s t‖^(n+1)) := by
  refine isBigO_iff.mpr ⟨((n+1 : ℕ) : ℝ) * G.V * G.C (n+1) * (2*G.V)^n,?_⟩
  filter_upwards [hz (ball_mem_nhds _ G.hR),hs (ball_mem_nhds _ G.hε)] with t htz hts
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (G.jets (z t) htz).finite_remainder (mem_ball_zero_iff.mp hts) n
    (G.speed (z t) htz) (G.fixed (n+1) (z t) htz)

/-- Smooth overlap law along a single old vertical transversal. There
is no geometric rate of growth assumed for any Taylor coefficients. -/
structure ChartContact (old : ℕ → ℂ) (g : ℕ → ℂ → ℂ) (Z Y : ℂ → ℂ)
    (Φ : ℂ × ℂ → ℂ) where
  A : FiniteGraph
  B : FiniteGraph
  y : ℝ → ℂ
  s : ℝ → ℝ
  dy : ℂ
  y0 : y 0 = 0
  hy : HasDerivAt y dy 0
  regular : dy ≠ 0
  s0 : s 0 = 0
  hs : DifferentiableAt ℝ s 0
  hz : Tendsto Z (𝓝 0) (𝓝 0)
  hΦ : AnalyticAt ℂ Φ (0,0)
  continuous : ContinuousAt (fun p : ℂ × ℝ => B.b 0 p.1 p.2) (0,0)
  vanishes : B.b 0 0 0 = 0
  old_jet : ∀ j, A.b j 0 0 = old j
  new_jet : ∀ᶠ z in 𝓝 (0:ℂ), ∀ j, B.b j z 0 = g j z
  old_height : ∀ᶠ t in 𝓝 (0:ℝ), A.f 0 t - A.f 0 0 = y t
  new_height : ∀ᶠ t in 𝓝 (0:ℝ), B.f (Z (y t)) (s t) - B.f (Z (y t)) 0 = Y (y t)
  slope : ∀ᶠ t in 𝓝 (0:ℝ), A.b 0 0 t = Φ (y t,B.b 0 (Z (y t)) (s t))

variable {old : ℕ → ℂ} {g : ℕ → ℂ → ℂ} {Z Y : ℂ → ℂ} {Φ : ℂ × ℂ → ℂ}

/-- Analyticity is used solely for a local bound on the slope change,
and the two graphs themselves are evaluated only at real parameters.
The expansion is compared with a different finite representative for
each order. -/
theorem ChartContact.finite_contact (H : ChartContact old g Z Y Φ) (n : ℕ) :
    (fun t => (∑ j ∈ Finset.range (n+1), old j * H.y t ^ j) -
      Φ (H.y t, truncated g Z Y (n+1) (H.y t)))
      =O[𝓝 (0:ℝ)] (fun t => ‖H.y t‖^(n+1)) := by
  let z := fun t => Z (H.y t)
  let P := fun t => ∑ j ∈ Finset.range (n+1), old j * H.y t^j
  let Q := fun t => truncated g Z Y (n+1) (H.y t)
  let u := fun t => H.B.b 0 (z t) (H.s t)
  let E := fun t => ‖H.y t‖ ^ (n+1)
  have hy : Tendsto H.y (𝓝 0) (𝓝 0) := by simpa only [H.y0] using H.hy.continuousAt.tendsto
  have hs : Tendsto H.s (𝓝 0) (𝓝 0) := by simpa only [H.s0] using H.hs.continuousAt.tendsto
  have hz : Tendsto z (𝓝 0) (𝓝 0) := H.hz.comp hy
  have hty : (fun t : ℝ => t) =O[𝓝 0] H.y := by
    simpa only [sub_zero,H.y0] using H.hy.isBigO_sub_rev H.regular
  have hsy : H.s =O[𝓝 0] H.y := by
    apply IsBigO.trans _ hty
    simpa only [sub_zero,H.s0] using H.hs.hasDerivAt.isBigO_sub
  have hA : (fun t => H.A.b 0 0 t - P t) =O[𝓝 0] E := by
    apply IsBigO.trans _ (hty.norm_left.norm_right.pow (n+1))
    refine (H.A.remainder (z := fun _ => 0) (s := fun t => t)
      tendsto_const_nhds tendsto_id n).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [H.old_height] with t ht
    simp only [P,H.old_jet,ht]
  have hB : (fun t => u t - Q t) =O[𝓝 0] E := by
    apply IsBigO.trans _ (hsy.norm_left.norm_right.pow (n+1))
    refine (H.B.remainder hz hs n).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [H.new_height,hz.eventually H.new_jet] with t ht hj
    change ∀ j, H.B.b j (Z (H.y t)) 0 = g j (Z (H.y t)) at hj
    simp only [z,u,Q,truncated,hj,ht]
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    have hu' := H.continuous.tendsto.comp (hz.prodMk_nhds hs)
    simpa only [H.vanishes,Function.comp_def] using hu'
  have hE : Tendsto E (𝓝 0) (𝓝 0) := by simpa using hy.norm.pow (n+1)
  have hQ : Tendsto Q (𝓝 0) (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using hu.sub (hB.trans_tendsto hE)
  have hDiff : (fun t => (H.y t,u t) - (H.y t,Q t)) =O[𝓝 0] E := by
    apply isBigO_norm_left.mp
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _)] using hB.norm_left
  have hD : (fun t => Φ (H.y t,u t) - Φ (H.y t,Q t)) =O[𝓝 0] E :=
    (H.hΦ.hasStrictFDerivAt.isBigO_sub.comp_tendsto
      ((hy.prodMk_nhds hu).prodMk_nhds (hy.prodMk_nhds hQ))).trans hDiff
  refine (hD.sub hA).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [H.slope] with t ht
  change Φ (H.y t,u t) - Φ (H.y t,Q t) - (H.A.b 0 0 t - P t) = P t - Φ (H.y t,Q t)
  change H.A.b 0 0 t = Φ (H.y t,u t) at ht
  rw [ht]
  ring

end Levi.Jets
