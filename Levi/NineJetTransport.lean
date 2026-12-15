import Levi.SmoothFiniteGraph

/-!
# Transport for rescaled transverse displacements

On a plaque, let the vertical unit be h(z) and subtract l(z) from the
slope. These quantities are constant on each fixed vertical line. Thus
the order n coefficient for the new height equals the old coefficient
times h(z)^n, with the slope correction only at order zero.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Topology Metric

private theorem scaled_transport {s : Set ℝ} {f v : ℝ → ℂ} {b : ℕ → ℝ → ℂ}
    (T : Transport s f v b) {c : ℂ} (hc : c ≠ 0) (l : ℂ) :
    Transport s (fun t => f t / c) (fun t => v t / c)
      (fun n t => (b n t - if n = 0 then l else 0) * c ^ n) := by
  intro t ht
  obtain ⟨hf,hb⟩ := T t ht
  refine ⟨hf.div_const c,?_⟩
  intro n
  convert ((hb n).sub_const (if n = 0 then l else 0)).mul_const (c^n) using 1
  simp only [Nat.succ_ne_zero,if_false,sub_zero,pow_succ]
  field_simp
  ring

/-- Rescale a finite graph with a nonvanishing germ, shrinking the horizontal
disk to obtain finite-order bounds. No prescribed growth of the bounds on
the coefficients is needed. -/
theorem FiniteGraph.scaled (G : FiniteGraph) {h l : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hn : h 0 ≠ 0) (hl : ContinuousAt l 0) :
    ∃ J : FiniteGraph, (∀ z t, J.f z t = G.f z t / h z) ∧
      (∀ n z t, J.b n z t = (G.b n z t - if n = 0 then l z else 0) * h z ^ n) := by
  let A := ‖h 0‖ + 1
  let B := ‖(h 0)⁻¹‖ + 1
  let D := ‖l 0‖ + 1
  have he : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) G.R ∧ h z ≠ 0 ∧
      ‖h z‖ < A ∧ ‖(h z)⁻¹‖ < B ∧ ‖l z‖ < D := by
    exact Eventually.and (ball_mem_nhds _ G.hR)
      ((hh.eventually_ne hn).and ((hh.norm.tendsto.eventually_lt_const
        (lt_add_one _)).and (((hh.inv₀ hn).norm.tendsto.eventually_lt_const
        (lt_add_one _)).and (hl.norm.tendsto.eventually_lt_const (lt_add_one _)))))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨⟨fun z t => G.f z t / h z,fun z t => G.v z t / h z,
      fun n z t => (G.b n z t - if n = 0 then l z else 0) * h z ^ n,
      r,G.ε,G.V * B,fun n => (G.C n + D) * A^n,hr,G.hε,?_,?_,?_⟩,
    fun _ _ => rfl,fun _ _ _ => rfl⟩
  · intro z hz
    obtain ⟨hz',hne,_⟩ := hr' hz
    exact scaled_transport (G.jets z hz') hne _
  · intro z hz t ht
    obtain ⟨hz',_,_,hb,_⟩ := hr' hz
    change ‖G.v z t / h z‖ ≤ G.V * B
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (G.speed z hz' t ht) hb.le (norm_nonneg _)
      ((norm_nonneg _).trans (G.speed z hz' t ht))
  · intro n z hz t ht
    obtain ⟨hz',_,ha,_,hd⟩ := hr' hz
    have hL : ‖if n = 0 then l z else 0‖ ≤ D := by
      split
      · exact hd.le
      · rw [norm_zero]; exact (norm_nonneg _).trans hd.le
    rw [norm_mul,norm_pow]
    have h1 := (norm_sub_le (G.b n z t) _).trans (add_le_add (G.fixed n z hz' t ht) hL)
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) ha.le n) (by positivity)
      ((norm_nonneg _).trans h1)

theorem FiniteGraph.ofScaledMoving {f : ℂ × ℝ → ℂ} {a b : ℝ} {p : ℂ × ℝ}
    (F : Graph f a b) (hp : p ∈ graphBox a b) {h l : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hn : h 0 ≠ 0) (hl : ContinuousAt l 0) :
    ∃ J : FiniteGraph, (∀ z t, J.f z t = f (p.1+z,p.2+t) / h z) ∧
      (∀ n z t, J.b n z t =
        (graphJet f (p.1+z,p.2+t) n - if n = 0 then l z else 0) * h z ^ n) := by
  obtain ⟨G,hf,hb⟩ := FiniteGraph.ofMoving F hp
  obtain ⟨J,ht,hj⟩ := G.scaled hh hn hl
  simp only [hf,hb] at ht hj
  exact ⟨J,ht,hj⟩

end Levi.Jets
