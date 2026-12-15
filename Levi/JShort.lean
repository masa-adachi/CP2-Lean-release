import Levi.JViability

/-!
# Uniform short complex-time steps for smooth vector fields

For a small complex parameter a we integrate the real-time field a J
on an interval strictly larger than [0,1]. The Picard fixed point stays
in a ball of radius proportional to ‖a‖, uniformly for nearby initial
conditions. The endpoint approximates the frozen field at the reference
point up to an error of order ‖a‖ (‖a‖ + ‖y − x‖).
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric
open scoped NNReal

/-- Retain the closed ball estimate from the Picard fixed point and use
an exterior time interval for ordinary derivatives at both endpoints. -/
private theorem bounded_solution {V : Vec → Vec} {y : Vec} {L : ℝ≥0} {R B : ℝ}
    (hB : 0 ≤ B) (h : IsPicardLindelof (fun _ => V) (-1) 0 2 y L R B) :
    ∃ u : ℝ → Vec, u 0 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (V (u t)) t) ∧
      ∀ t : ℝ, u t ∈ closedBall y R := by
  let P : PicardLindelof Vec :=
    ⟨fun _ => V, -1, 2, ⟨0,h.ht₀⟩, y, ⟨B,hB⟩, ⟨R,h.hR⟩, L, h⟩
  obtain ⟨f,hf⟩ := P.exists_fixed
  refine ⟨f.toFun ∘ P.proj,?_,?_,fun t => f.mem_closedBall (P.proj t)⟩
  · change f.toFun (P.proj P.t₀) = P.x₀
    rw [P.proj_coe,f.map_t₀]
  · intro t ht
    have hl : P.tMin < t := lt_of_lt_of_le (by change (-1 : ℝ) < 0; norm_num) ht.1
    have hr : t < P.tMax := lt_of_le_of_lt ht.2 (by change (1 : ℝ) < 2; norm_num)
    have hd := f.hasDerivWithinAt_next (P.proj t)
    rw [hf,P.proj_of_mem ⟨hl.le,hr.le⟩] at hd
    exact hd.hasDerivAt (Icc_mem_nhds hl hr)

private theorem endpoint_estimate {x y : Vec} {u : ℝ → Vec} {V : Vec → Vec} {a : ℂ}
    {L : ℝ≥0} {B : ℝ} {U : Set Vec}
    (hB : 1 ≤ B) (hx : x ∈ U) (hlip : LipschitzOnWith L V U)
    (h0 : u 0 = y)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (a • V (u t)) t)
    (hmem : ∀ t : ℝ, u t ∈ U) (hbd : ∀ t : ℝ, ‖u t - y‖ ≤ B * ‖a‖) :
    ‖u 1 - y - a • V x‖ ≤ ((L : ℝ) + 1) * B * ‖a‖ * (‖a‖ + ‖y - x‖) := by
  let g := fun t : ℝ => u t - y - t • (a • V x)
  let dg := fun t : ℝ => a • V (u t) - a • V x
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (dg t) (Icc (0 : ℝ) 1) t := by
    have he := ((hd t ht).sub_const y).sub ((hasDerivAt_id' t).smul_const (a • V x))
    rw [one_smul] at he
    exact he.hasDerivWithinAt
  have hb (t : ℝ) (_ : t ∈ Ico (0 : ℝ) 1) :
      ‖dg t‖ ≤ ((L : ℝ) + 1) * B * ‖a‖ * (‖a‖ + ‖y - x‖) := by
    have hyx := dist_triangle (u t) y x
    simp only [dist_eq_norm] at hyx
    have hux : ‖u t - x‖ ≤ B * (‖a‖ + ‖y - x‖) := by
      rw [mul_add]
      exact hyx.trans (add_le_add (hbd t) (le_mul_of_one_le_left (norm_nonneg _) hB))
    unfold dg
    rw [← smul_sub,norm_smul]
    calc
      _ ≤ ‖a‖ * ((L : ℝ) * ‖u t - x‖) :=
        mul_le_mul_of_nonneg_left (lipschitzOnWith_iff_norm_sub_le.mp hlip (hmem t) hx)
          (norm_nonneg _)
      _ ≤ ‖a‖ * (((L : ℝ) + 1) * (B * (‖a‖ + ‖y - x‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one) hux
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  simpa only [g,h0,sub_self,zero_smul,sub_zero,one_smul] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb

theorem short_step_of_smooth {V : Vec → Vec} (hvf : ContDiff ℝ 1 V) (x : Vec) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ y : Vec, ‖y - x‖ ≤ ε → ∀ a : ℂ, ‖a‖ ≤ ε →
    ∃ u : ℝ → Vec, u 0 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (a • V (u t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u t - y‖ ≤ C * ‖a‖) ∧
      ‖u 1 - y - a • V x‖ ≤ C * ‖a‖ * (‖a‖ + ‖y - x‖) := by
  have hd := hvf.contDiffAt (x := x)
  obtain ⟨L,U,hU,hlip⟩ := hd.exists_lipschitzOnWith
  let B := ‖V x‖ + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (norm_nonneg _)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hv : ∀ᶠ z in 𝓝 x, ‖V z‖ < B :=
    hd.continuousAt.norm.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hv)
  let ε := (ρ / 2) / (2 * B + 1)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨((L : ℝ) + 1) * (2 * B), ε, by positivity,hε,?_⟩
  intro y hy a ha
  let R := 2 * B * ‖a‖
  have hsub (z : Vec) (hz : z ∈ closedBall y R) : z ∈ U ∧ ‖V z‖ < B := by
    apply hs
    apply mem_ball.mpr
    have hdxy : dist y x ≤ ε := by rwa [dist_eq_norm]
    have hle : R ≤ 2 * B * ε := mul_le_mul_of_nonneg_left ha (by positivity)
    calc
      _ ≤ dist z y + dist y x := dist_triangle _ _ _
      _ ≤ 2 * B * ε + ε := add_le_add ((mem_closedBall.mp hz).trans hle) hdxy
      _ = ρ / 2 := by
        rw [← add_one_mul, mul_comm]
        exact div_mul_cancel₀ _ (by positivity : 2 * B + 1 ≠ 0)
      _ < ρ := half_lt_self hρ
  have hp : IsPicardLindelof (fun _ z => a • V z) (-1) 0 2 y (‖a‖₊ * L) R (‖a‖ * B) := by
    refine ⟨by norm_num,by unfold R; positivity,?_,fun _ _ => continuousOn_const,?_,?_⟩
    · intro t ht
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro z hz w hw
      rw [← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lipschitzOnWith_iff_norm_sub_le.mp hlip
        (hsub z hz).1 (hsub w hw).1) (norm_nonneg _)
    · intro t ht z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hsub z hz).2.le (norm_nonneg _)
    · norm_num [R]
      apply le_of_eq
      ring
  obtain ⟨u,h0,hder,hmem⟩ := bounded_solution (by positivity) hp
  have hbd (t : ℝ) : ‖u t - y‖ ≤ R := by
    rw [← dist_eq_norm]; exact mem_closedBall.mp (hmem t)
  refine ⟨u,h0,hder,?_,?_⟩
  · intro t _
    exact (hbd t).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left L.coe_nonneg)) (norm_nonneg _))
  · exact endpoint_estimate (B := 2 * B) (by linarith only [hB]) (mem_of_mem_nhds hU) hlip
      h0 hder (fun t => (hsub _ (hmem t)).1) hbd

theorem short_step (d : ℕ) (x : Vec) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ y : Vec, ‖y - x‖ ≤ ε → ∀ a : ℂ, ‖a‖ ≤ ε →
    ∃ u : ℝ → Vec, u 0 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (a • J d (u t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u t - y‖ ≤ C * ‖a‖) ∧
      ‖u 1 - y - a • J d x‖ ≤ C * ‖a‖ * (‖a‖ + ‖y - x‖) := by
  apply short_step_of_smooth
  simpa only [one_smul] using contDiff_field 1 d

end Levi.CP2.Jouanolou
