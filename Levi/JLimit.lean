import Levi.JNear

/-!
# Upper limits of invariant cones

For closedness, approximate a closure point to scale 1/(n+1) using only
indices at least n. A strictly increasing subsequence then witnesses
membership in the upper limit. Nontriviality survives because the cones
meet a common compact unit sphere.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric

theorem upper_closed (S : ℕ → Set Vec) : IsClosed (upperLimit S) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hnear (n : ℕ) : ∃ k : ℕ, ∃ y : Vec, n ≤ k ∧ y ∈ S k ∧
      dist y x < 1 / ((n : ℝ) + 1) := by
    let ε := 1 / ((n : ℝ) + 1)
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx (ball x ε) isOpen_ball (mem_ball_self he)
    obtain ⟨φ,hφ,v,hv,ht⟩ := hz'
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop n).and
      (ht.eventually (isOpen_ball.eventually_mem hz))).exists
    exact ⟨φ i,v i,hi.trans (hφ.id_le i),hv i,mem_ball.mp hi'⟩
  choose k y hk hy he using hnear
  have ht : Tendsto y atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn
    exact (he n).trans hn
  obtain ⟨ψ,hψ,hkψ⟩ := strictMono_subseq_of_id_le hk
  exact ⟨k ∘ ψ, hkψ, y ∘ ψ, fun n => hy (ψ n), ht.comp hψ.tendsto_atTop⟩

variable {d : ℕ} {F : ℕ → Form d} {S : ℕ → Set Vec}

theorem upper_scale (h : ∀ n, Admissible (F n) (S n))
    {x : Vec} (hx : x ∈ upperLimit S) (c : ℂ) : c • x ∈ upperLimit S := by
  obtain ⟨φ,hφ,y,hy,ht⟩ := hx
  exact ⟨φ,hφ,fun n => c • y n,fun n => (h (φ n)).scale (hy n) c,ht.const_smul c⟩

theorem upper_nontrivial (h : ∀ n, Admissible (F n) (S n))
    (hne : ∀ n, ∃ v ∈ S n, v ≠ 0) : ∃ v ∈ upperLimit S, v ≠ 0 := by
  choose v hv hn using hne
  let u := fun n => (‖v n‖ : ℂ)⁻¹ • v n
  have hu (n : ℕ) : u n ∈ sphere (0 : Vec) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    unfold u
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn n))]
  obtain ⟨z,hz,φ,hφ,ht⟩ := (isCompact_sphere 0 1).tendsto_subseq hu
  exact ⟨z, ⟨φ,hφ,u ∘ φ,fun n => (h (φ n)).scale (hv (φ n)) _,ht⟩, sphere_ne hz⟩

end Levi.CP2.Jouanolou
