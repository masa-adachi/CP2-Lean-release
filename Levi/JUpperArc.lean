import Levi.JViability
import Levi.JNear

/-!
# Stability of tangent arcs under a sequential upper limit

A uniform first-order approximation to a direction at nearby points
controls the distance from a short straight segment to each closed set.
The comparison uses the distance at a nearest point, so no common domain
or common remainder estimate for the original arcs is needed. Passing
to a cluster point of nearest points gives the desired little-o estimate.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric Asymptotics

variable {x w : Vec} {E : Set Vec} {δ ε : ℝ}

/-- Reparametrize a complex tangent arc by a line of chosen slope. -/
private theorem line_arc {u : ℂ → Vec} {b y : Vec} (h0 : u 0 = y)
    (hu : ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ E) (hd : HasDerivAt u b 0) (t : ℝ) (z : ℂ) :
    ∃ g : ℝ → Vec, g t = y ∧ HasDerivAt g (z • b) t ∧ ∀ᶠ r in 𝓝 t, g r ∈ E := by
  let p : ℝ → ℂ := fun r => ↑(r - t) * z
  have hp : p t = 0 := by simp [p]
  have hd' : HasDerivAt p z t := by
    simpa only [Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' t).sub_const t).ofReal_comp.mul_const z)
  have hb : HasDerivAt u b (p t) := by rwa [hp]
  refine ⟨u ∘ p,by simp [hp,h0],hb.scomp t hd',?_⟩
  exact hd'.continuousAt.tendsto.eventually (by rw [hp]; exact hu)

/-- At a nearest point with a suitable tangent arc, transfer the bound
on the slope of the norm difference to the distance function. -/
private theorem line_slope {z : ℂ} {f : ℝ → Vec} {t : ℝ} {y b : Vec}
    (hf : HasDerivAt f (z • w) t) (he : infDist (f t) E = dist (f t) y)
    {u : ℂ → Vec} (h0 : u 0 = y) (hu : ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ E)
    (hd : HasDerivAt u b 0) (hb : ‖b-w‖ ≤ ε) (r : ℝ) (hr : ε * ‖z‖ < r) :
    ∃ᶠ s in 𝓝[>] t, (s-t)⁻¹ * (infDist (f s) E - infDist (f t) E) < r := by
  obtain ⟨g,hg,hg',hm⟩ := line_arc h0 hu hd t z
  have hlt : ‖z • w - z • b‖ < r := by
    rw [← smul_sub,norm_smul,norm_sub_rev,mul_comm]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg z)).trans_lt hr
  have hfreq := ((hf.sub hg').hasDerivWithinAt (s := Ici t)).liminf_right_slope_norm_le hlt
  have hp : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  refine (hfreq.and_eventually ((hm.filter_mono nhdsWithin_le_nhds).and hp)).mono ?_
  rintro s ⟨hs,hsE,hst⟩
  rw [he]
  simp only [Pi.sub_apply,hg,← dist_eq_norm] at hs
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub (infDist_le_dist_of_mem hsE) le_rfl)
    (inv_nonneg.mpr (sub_nonneg.mpr hst.le))) hs

/-- The distance to E grows by at most ε ‖z‖ along a short segment
with displacement z • w. Only the starting error needs to be added. -/
theorem segment_distance (hE : IsClosed E) {p : Vec} (hp : p ∈ E)
    (ht : ∀ y ∈ E, ‖y-x‖ ≤ δ → ∃ u : ℂ → Vec, u 0 = y ∧
      (∀ᶠ t in 𝓝 (0:ℂ), u t ∈ E) ∧ ∃ b : Vec, HasDerivAt u b 0 ∧ ‖b-w‖ ≤ ε)
    {z : ℂ} (hz : 2 * ‖z • w‖ + dist x p ≤ δ) :
    infDist (x + z • w) E ≤ dist x p + ε * ‖z‖ := by
  let f := fun t : ℝ => x + t • (z • w)
  have h0 : f 0 = x := by simp [f]
  have h1 : f 1 = x + z • w := by simp [f]
  have hd (t : ℝ) : HasDerivAt f (z • w) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (z • w)).const_add x)
  have hc : ContinuousOn (fun t => infDist (f t) E) (Icc 0 1) :=
    (continuous_infDist_pt E).comp_continuousOn (fun t _ => (hd t).continuousAt.continuousWithinAt)
  have ha : infDist (f 0) E ≤ dist x p := by rw [h0]; exact infDist_le_dist_of_mem hp
  have hcmp : ∀ t ∈ Ico (0 : ℝ) 1, ∀ r, ε * ‖z‖ < r →
      ∃ᶠ s in 𝓝[>] t, (s-t)⁻¹ * (infDist (f s) E - infDist (f t) E) < r := by
    intro t ht'
    obtain ⟨y,hy,he⟩ := hE.exists_infDist_eq_dist ⟨p,hp⟩ (f t)
    have hs : dist (f t) x ≤ ‖z • w‖ := by
      unfold f
      rw [dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'.2.le
    have hc' : dist y (f t) ≤ dist (f t) p := by
      rw [dist_comm, ← he]
      exact infDist_le_dist_of_mem hp
    have hyx : ‖y - x‖ ≤ δ := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle y (f t) x, hc', dist_triangle (f t) x p,hs,hz]
    obtain ⟨u,hu,hm,b,hb,hbw⟩ := ht y hy hyx
    exact line_slope (hd t) he hu hm hb hbw
  have hh := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := ε * ‖z‖)
    (f' := fun _ => ε * ‖z‖) hc hcmp ha (by intros; simp) 1 ⟨zero_le_one,le_rfl⟩
  simpa only [h1,gronwallBound_K0,sub_zero,mul_one] using hh

variable {S : ℕ → Set Vec} {φ : ℕ → ℕ} {y : ℕ → Vec}

/-- For any fixed target, choose nearest points along a subsequence.
The distance to the sets then converges to the distance from the target
to a point in the sequential upper limit. -/
private theorem nearest_limit (hs : ∀ n, IsClosed (S n))
    (hφ : StrictMono φ) (hy : ∀ n, y n ∈ S (φ n)) (hl : Tendsto y atTop (𝓝 x))
    (p : Vec) :
    ∃ q ∈ upperLimit S,
      ∀ r : ℝ, (∀ᶠ n in atTop, infDist p (S (φ n)) ≤ dist x (y n) + r) → dist p q ≤ r := by
  choose v hv he using fun n =>
    (hs (φ n)).exists_infDist_eq_dist (show (S (φ n)).Nonempty from ⟨_,hy n⟩) p
  obtain ⟨R,hR⟩ := (isBounded_range_of_tendsto y hl).subset_closedBall p
  have hmem (n : ℕ) : v n ∈ closedBall p R := by
    rw [mem_closedBall,dist_comm,← he]
    refine (infDist_le_dist_of_mem (hy n)).trans ?_
    rw [dist_comm]
    exact hR (mem_range_self n)
  obtain ⟨q,_,σ,hσ,hq⟩ := (isCompact_closedBall p R).tendsto_subseq hmem
  refine ⟨q,⟨φ ∘ σ,hφ.comp hσ,v ∘ σ,fun n => hv (σ n),hq⟩,?_⟩
  intro r h
  have ht : Tendsto (fun n => dist x (y (σ n)) + r) atTop (𝓝 r) := by
    simpa only [dist_self,zero_add,Function.comp_apply] using
      ((tendsto_const_nhds (x := x)).dist (hl.comp hσ.tendsto_atTop)).add_const r
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hq) ht
  filter_upwards [hσ.tendsto_atTop.eventually h] with n hn
  exact (he (σ n)).symm.le.trans hn

/-- Obtain a complex tangent arc on the upper limit at a nonzero point.
The limiting arc is only required to be differentiable at the center. -/
theorem upper_arc {S : ℕ → Set Vec} {x : Vec} (hx : x ∈ upperLimit S)
    (_hne : x ≠ 0) {w : Vec} (hs : ∀ n, IsClosed (S n))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ y ∈ S n, ‖y-x‖ ≤ δ → ∃ u : ℂ → Vec,
        u 0 = y ∧ (∀ᶠ t in 𝓝 (0:ℂ), u t ∈ S n) ∧
        ∃ b : Vec, HasDerivAt u b 0 ∧ ‖b-w‖ ≤ ε) :
    ∃ u : ℂ → Vec, u 0 = x ∧ HasDerivAt u w 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ upperLimit S := by
  obtain ⟨φ,hφ,y,hy,hl⟩ := hx
  choose u hu hb using fun z : ℂ => nearest_limit hs hφ hy hl (x + z • w)
  have h0 : u 0 = x := by
    have he : dist (x + (0 : ℂ) • w) (u 0) ≤ 0 := by
      apply hb
      filter_upwards with n
      simp only [zero_smul,add_zero]
      exact infDist_le_dist_of_mem (hy n)
    simpa only [zero_smul,add_zero,dist_le_zero,eq_comm] using he
  refine ⟨u,h0,?_,Eventually.of_forall hu⟩
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := ht ε hε
  have hsmall : ∀ᶠ z in 𝓝 (0:ℂ), 2 * ‖z • w‖ < δ := by
    have hc : Continuous (fun z : ℂ => 2 * ‖z • w‖) := by fun_prop
    exact (hc.tendsto 0).eventually_lt_const (by simpa using hδ)
  filter_upwards [hsmall] with z hz
  simp only [h0,sub_zero]
  have hxy : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) := by
    simpa only [dist_self] using ((tendsto_const_nhds (x := x)).dist hl)
  rw [sub_sub,← dist_eq_norm,dist_comm]
  apply hb
  filter_upwards [hφ.tendsto_atTop.eventually hclose,
    hxy.eventually_lt_const (sub_pos.mpr hz)] with n hn hd
  exact segment_distance (hs (φ n)) (hy n) hn (by linarith only [hd])

end Levi.CP2.Jouanolou
