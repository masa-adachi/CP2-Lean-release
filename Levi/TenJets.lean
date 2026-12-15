import Levi.TenHorizontal

/-!
# Simultaneous jet cancellation in dimension two

For each bidisk we impose N² scalar conditions. Vanishing of the
rectangular array of Taylor coefficients gives a factor t^N on each
radial line, with a continuous remainder at the origin. The disk
maximum principle gives a uniform bound on the half bidisk.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology DiscCover

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem continuous_sum_at (f : κ → ℂ → ℂ) (h : ∀ k, ContinuousAt (f k) 0) :
    ContinuousAt (fun x => ∑ k, f k x) 0 :=
  tendsto_finset_sum (f := f) (a := fun k => f k 0) Finset.univ (fun k _ => h k)

private theorem shift_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    ContinuousAt (shift g n) 0 := by
  suffices DifferentiableOn ℂ (shift g n) (ball 0 1) from
    this.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)
  induction n with
  | zero => exact hg
  | succ n ih => exact (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr ih

private theorem factor_line (f : κ → D₂ → ℂ) (N : ℕ) (a : κ → ℂ)
    (hol : ∀ k z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (f k) z)
    (zero : ∀ i < N, ∀ j < N, ∑ k, a k * shift (axial (f k) i) j 0 = 0)
    (v : D₂) (l n : ℕ) (hl : n + l ≤ N) :
    ∃ G : ℂ → ℂ, ContinuousAt G 0 ∧
      ∀ t : ℂ, (∑ k, a k * horiz (f k) n (t • v)) = t ^ l * G t := by
  induction l generalizing n with
  | zero =>
    refine ⟨fun t => ∑ k, a k * horiz (f k) n (t • v),?_,by simp⟩
    apply continuous_sum_at (fun k t => a k * horiz (f k) n (t • v))
    intro k
    have h : ContinuousAt (horiz (f k) n) ((0:ℂ) • v) := by
      rw [zero_smul]
      exact horiz_cont (hol k) n
    exact continuousAt_const.mul (h.comp (f := fun t : ℂ => t • v) (x := 0)
      (continuousAt_id.smul continuousAt_const))
  | succ l ih =>
    obtain ⟨G,hG,eG⟩ := ih (n+1) (by omega)
    let H : ℂ → ℂ := fun y => ∑ k, a k * shift (axial (f k) n) (l+1) y
    have hH : ContinuousAt H 0 := by
      apply continuous_sum_at (fun k y => a k * shift (axial (f k) n) (l+1) y)
      intro k
      exact continuousAt_const.mul (shift_ball (g := axial (f k) n)
        (vertical_hol (hol k) n (x := 0) (by simp)) (l+1))
    have eH (y : ℂ) : (∑ k, a k * axial (f k) n y) = y ^ (l+1) * H y :=
      shift_factor _ _ _ (fun j hj => zero n (by omega) j (by omega)) y
    refine ⟨fun t => v.1 * G t + v.2 ^ (l+1) * H (t * v.2),?_,?_⟩
    · have he : ContinuousAt H (0 * v.2) := by rwa [zero_mul]
      exact (continuousAt_const.mul hG).add (continuousAt_const.mul
        (he.comp (x := 0) (f := fun t => t * v.2) (continuousAt_id.mul continuousAt_const)))
    intro t
    have ht : (∑ k, a k * horiz (f k) n (t • v)) =
        (t * v.1) * (∑ k, a k * horiz (f k) (n+1) (t • v)) +
        ∑ k, a k * axial (f k) n (t * v.2) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_left_comm,← mul_add]
      congr 1
      exact (sub_eq_iff_eq_add.mp (horiz_step (f k) n (t • v)).symm)
    rw [ht,eG,eH,mul_pow,pow_succ]
    ring

private theorem zero_of_factor (f : κ → ℂ → ℂ) (a : κ → ℂ) (N : ℕ)
    (hol : ∀ k, DifferentiableOn ℂ (f k) (closedBall 0 1))
    {G : ℂ → ℂ} (hG : ContinuousAt G 0)
    (eq : ∀ t : ℂ, (∑ k, a k * f k t) = t ^ N * G t) :
    ∀ j < N, ∑ k, a k * shift (f k) j 0 = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let H := fun t => ∑ k, a k * shift (f k) j t
    have hH : ContinuousAt H 0 := by
      apply continuous_sum_at (fun k t => a k * shift (f k) j t)
      intro k
      exact continuousAt_const.mul
        ((shift_hol (hol k) j).continuousOn.continuousAt (closedBall_mem_nhds _ zero_lt_one))
    have hv : Tendsto (fun t : ℂ => t ^ (N-j) * G t) (𝓝 0) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℂ => t ^ (N-j) * G t) 0 := (continuousAt_id.pow _).mul hG
      simpa only [zero_pow (by omega : N-j ≠ 0),zero_mul] using h.tendsto
    apply tendsto_nhds_unique_of_eventuallyEq
      (hH.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))
      (hv.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply mul_left_cancel₀ (pow_ne_zero j (show t ≠ 0 from ht))
    have hs := shift_factor f a j (fun m hm => ih m hm (hm.trans hj)) t
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj.le]
    exact hs.symm.trans (eq t)

/-- The mixed jet hypotheses give the one-variable Schwarz estimate
with the same constant for every radial line. -/
theorem bidisk_bound (f : κ → D₂ → ℂ) (a : κ → ℂ) (N : ℕ)
    (hol : ∀ k z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (f k) z)
    (zero : ∀ i < N, ∀ j < N, ∑ k, a k * shift (axial (f k) i) j 0 = 0)
    {B : ℝ} (bound : ∀ z : D₂, ‖z‖ ≤ 1 → ‖∑ k, a k * f k z‖ ≤ B)
    {z : D₂} (hz : ‖z‖ ≤ 1/2) :
    ‖∑ k, a k * f k z‖ ≤ (1/2:ℝ)^N * B := by
  let v : D₂ := (2:ℂ) • z
  have hv : ‖v‖ ≤ 1 := by unfold v; rw [norm_smul,Complex.norm_two]; linarith
  have ht (t : ℂ) (h : ‖t‖ ≤ 1) : ‖t • v‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ h (norm_nonneg _) hv
  let g : κ → ℂ → ℂ := fun k t => f k (t • v)
  have hg (k) : DifferentiableOn ℂ (g k) (closedBall 0 1) := by
    intro t h
    exact ((hol k _ (ht _ (mem_closedBall_zero_iff.mp h))).comp t
      (f := fun t : ℂ => t • v) (differentiableAt_id.smul (differentiableAt_const _))).differentiableWithinAt
  obtain ⟨G,hG,eG⟩ := factor_line f N a hol zero v N 0 (by simp)
  have h0 := zero_of_factor g a N hg hG eG
  have he := half_bound g a N hg h0 (fun t h => bound _ (ht t h))
    (z := (1/2:ℂ)) (by simp [norm_div])
  have hv' : (1/2:ℂ) • v = z := by
    rw [show v = (2:ℂ) • z from rfl,smul_smul]
    norm_num
  simpa only [g,hv'] using he

theorem kill_jets (f : ι → κ → D₂ → ℂ) (N : ℕ)
    (hol : ∀ i k z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (f i k) z)
    (h : Fintype.card ι * N^2 < Fintype.card κ) :
    ∃ a : κ → ℂ, a ≠ 0 ∧ ∀ i (B : ℝ), 0 ≤ B →
      (∀ z : D₂, ‖z‖ ≤ 1 → ‖∑ k, a k * f i k z‖ ≤ B) →
      ∀ z : D₂, ‖z‖ ≤ 1/2 → ‖∑ k, a k * f i k z‖ ≤ 3 * (1/2:ℝ)^N * B := by
  have hc : Fintype.card (ι × Fin N) * N < Fintype.card κ := by
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_assoc,sq] using h
  obtain ⟨a,ha,hz⟩ := DiscCover.kill_jets
    (fun p : ι × Fin N => fun k => axial (f p.1 k) p.2) N hc
  refine ⟨a,ha,?_⟩
  intro i B hB hb z hz'
  have hv := bidisk_bound (f i) a N (hol i) (fun n hn => hz (i,⟨n,hn⟩)) hb hz'
  exact hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) hB)

end Levi.CP2.Ten
