import Levi.EuclideanGraph

/-!
# Local compactness from the flat gradient estimate

A bound for the Laplacian on a neighborhood, valid eventually in the
sequence, gives a common derivative bound on a smaller ball. The resulting
local equicontinuity of the tails suffices for diagonal extraction.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.Dirichlet
open scoped ContDiff

variable {U : Set Vec} {u : ℕ → Vec → ℝ} {C : ℝ}

private theorem flat_tail_gradient (h : GradientBound) (ho : IsOpen U)
    (hs : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (u n) x) (hb : ∀ n, ∀ x ∈ U, |u n x| ≤ C)
    (hl : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, |flatLap (u p.1) p.2| ≤ M)
    (x : Vec) (hx : x ∈ U) :
    ∃ r > 0, ∃ B > 0, ball x r ⊆ U ∧
      ∀ᶠ n in atTop, ∀ y ∈ ball x r, ‖fderiv ℝ (u n) y‖ ≤ B := by
  obtain ⟨M,hm⟩ := hl x hx
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp hm
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hq (ho.mem_nhds hx))
  obtain ⟨D,hD,hg⟩ := h (r/2) (half_pos hr)
  let A := max 1 (max C M)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r/2,half_pos hr,D*A,mul_pos hD hA,fun y hy =>
    (hball (mem_ball.mpr ((mem_ball.mp hy).trans_le (half_le_self hr.le)))).2,?_⟩
  filter_upwards [hp] with n hn y hy
  apply hg y (u n) A hA.le
  intro z hz
  have hz' : z ∈ ball x r := mem_ball.mpr
    ((dist_triangle z y x).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves r)))
  obtain ⟨hzq,hzU⟩ := hball hz'
  exact ⟨hs n z hzU,(hb n z hzU).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hpq hn hzq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem flat_extract (h : GradientBound) (ho : IsOpen U)
    (hs : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (u n) x) (hb : ∀ n, ∀ x ∈ U, |u n x| ≤ C)
    (hl : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, |flatLap (u p.1) p.2| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Vec → ℝ, ContinuousOn f U ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) f atTop U := by
  classical
  have he : TailEquicontinuous (fun n (x : U) => u n x.val) := by
    intro x ε hε
    obtain ⟨r,hr,B,hB,hsub,hg⟩ := flat_tail_gradient h ho hs hb hl x x.property
    have hd : 0 < min r (ε/B) := lt_min hr (div_pos hε hB)
    refine ⟨Subtype.val ⁻¹' ball x.val (min r (ε/B)),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hd),?_⟩
    filter_upwards [hg] with n hn y hy
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp
      (mem_ball.mp (show y.val ∈ ball x.val (min r (ε/B)) from hy))
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((convex_ball x.val r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := u n) (C := B)
      (fun z hz => (hs n z (hsub hz)).differentiableAt (by simp)) hn
      (mem_ball_self hr) (mem_ball.mpr hy₁)) ?_
    rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ hB).mp hy₂
  have hc (x : U) : ∃ t : Set ℝ, IsCompact t ∧ ∀ n, u n x.val ∈ t :=
    ⟨Icc (-C) C,isCompact_Icc,fun n => abs_le.mp (hb n x x.property)⟩
  obtain ⟨φ,hφ,v,hv,ht,_⟩ := he.extract hc
  let f (x : Vec) := if hx : x ∈ U then v ⟨x,hx⟩ else 0
  have heq : f ∘ (Subtype.val : U → Vec) = v := by
    funext x
    exact dif_pos x.property
  refine ⟨φ,hφ,f,continuousOn_iff_continuous_restrict.mpr ?_,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_⟩
  · change Continuous (f ∘ (Subtype.val : U → Vec))
    rwa [heq]
  · rwa [heq]

end Levi.CP2.ConeMetric
