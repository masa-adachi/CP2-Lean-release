import Levi.PencilBarriers

/-!
# The Perron method on bounded planar domains

The competitors are continuous viscosity subsolutions. They are closed
under finite maxima and under harmonic replacement on interior disks.
A countable dense subset of their combined graph suffices to construct
the envelope, using interior compactness of bounded harmonic functions.
The boundary barriers provide continuity up to every boundary point.
-/

noncomputable section
namespace Levi.ConePencil.PlanarPoisson
open Set Filter Topology Metric Levi.Transverse PlanarCompact
open scoped ContDiff

namespace Perron
variable {D : Set ℂ} {u v g : ℂ → ℝ} {c : ℂ} {r : ℝ}

/-- Comparison with smooth test functions from above. -/
structure Subharmonic (D : Set ℂ) (u : ℂ → ℝ) : Prop where
  cont : ContinuousOn u (closure D)
  test : ∀ x ∈ D, ∀ φ : ℂ → ℝ, ContDiffAt ℝ ∞ φ x →
    IsLocalMax (fun z => u z - φ z) x → 0 ≤ planarLap φ x

theorem of_smooth (hu : TruncRegular D u) (he : ∀ z ∈ D, 0 ≤ planarLap u z) :
    Subharmonic D u := by
  refine ⟨hu.cont,?_⟩
  intro x hx φ hφ hm
  have h := planarLap_at_max ((hu.smooth x hx).sub hφ) hm
  rw [planarLap_sub (hu.smooth x hx) hφ] at h
  exact (he x hx).trans (sub_nonpos.mp h)

theorem Subharmonic.compare (h : Subharmonic D u) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hv : TruncRegular D v)
    (he : ∀ z ∈ D, planarLap v z ≤ 0) (ht : ∀ z ∈ frontier D, u z ≤ v z)
    (x) (hx : x ∈ D) : u x ≤ v x := by
  by_contra! hp
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  obtain ⟨ε,hε,hgap⟩ := exists_pos_mul_lt (sub_pos.mpr hp) (R^2)
  let q := fun z : ℂ => 0 + ε * ‖z‖ ^ 2
  have hq (z : ℂ) : ContDiffAt ℝ ∞ q z :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hc : Continuous q := continuous_iff_continuousAt.mpr (fun z => (hq z).continuousAt)
  obtain ⟨y,hy,hm⟩ := hb.isCompact_closure.exists_isMaxOn ⟨x,subset_closure hx⟩
    (h.cont.sub (hv.cont.sub hc.continuousOn))
  have hi : y ∈ D := by
    by_contra hn
    have hf : y ∈ frontier D := by rw [ho.frontier_eq]; exact ⟨hy,hn⟩
    have hxy : u x - (v x - q x) ≤ u y - (v y - q y) := hm (subset_closure hx)
    have hsmall := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg y) (hR y hy) 2) hε.le).trans_lt hgap
    unfold q at hxy
    linarith only [ht y hf,hxy,hsmall,mul_nonneg hε.le (sq_nonneg ‖x‖)]
  have hmax := h.test y hi _ ((hv.smooth y hi).sub (hq y))
    (hm.isLocalMax (mem_of_superset (ho.mem_nhds hi) subset_closure))
  rw [planarLap_sub (hv.smooth y hi) (hq y), planarLap_quadratic] at hmax
  linarith only [hmax,hε,he y hi]

private theorem inherits {x : ℂ} {φ : ℂ → ℝ}
    (hm : IsLocalMax (fun z => u z - φ z) x)
    (hle : ∀ᶠ z in 𝓝 x, v z ≤ u z) (he : u x = v x) :
    IsLocalMax (fun z => v z - φ z) x := by
  change ∀ᶠ z in 𝓝 x, u z - φ z ≤ u x - φ x at hm
  rw [he] at hm
  change ∀ᶠ z in 𝓝 x, v z - φ z ≤ v x - φ x
  exact (hle.and hm).mono fun _ h => (sub_le_sub_right h.1 _).trans h.2

structure Competitor (D : Set ℂ) (g u : ℂ → ℝ) : Prop extends Subharmonic D u where
  boundary : ∀ z ∈ frontier D, u z ≤ g z

theorem Competitor.maximum (hu : Competitor D g u) (hv : Competitor D g v) :
    Competitor D g (fun z => max (u z) (v z)) := by
  refine ⟨⟨hu.cont.sup hv.cont,?_⟩,fun z hz => max_le (hu.boundary z hz) (hv.boundary z hz)⟩
  intro x hx φ hφ hm
  rcases le_total (u x) (v x) with h|h
  · exact hv.test x hx φ hφ (inherits hm (Eventually.of_forall (fun _ => le_max_right _ _))
      (max_eq_right h))
  · exact hu.test x hx φ hφ (inherits hm (Eventually.of_forall (fun _ => le_max_left _ _))
      (max_eq_left h))

/-- The only local existence theorem used by the Perron construction. -/
def Disks : Prop :=
  ∀ {c : ℂ} {r : ℝ}, 0 < r → ∀ {g : ℂ → ℝ}, ContinuousOn g (sphere c r) →
    ∃ u : ℂ → ℝ, ContinuousOn u (closedBall c r) ∧ EqOn u g (sphere c r) ∧
      ∀ x ∈ ball c r, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0

/-- A harmonic replacement stays in the class, including at its seam. -/
theorem Competitor.replace (hu : Competitor D g u) (ho : IsOpen D) (hd : Disks)
    (hr : 0 < r) (hc : closedBall c r ⊆ D) :
    ∃ w, Competitor D g w ∧ (∀ z, u z ≤ w z) ∧
      ∀ z ∈ ball c r, ContDiffAt ℝ ∞ w z ∧ planarLap w z = 0 := by
  classical
  obtain ⟨v,hv,ht,he⟩ := hd hr (hu.cont.mono
    ((sphere_subset_closedBall.trans hc).trans subset_closure))
  have hc' : closure (ball c r) ⊆ closure D := by
    rw [closure_ball c hr.ne']
    exact hc.trans subset_closure
  have hs : Subharmonic (ball c r) u :=
    ⟨hu.cont.mono hc',fun z hz => hu.test z (hc (ball_subset_closedBall hz))⟩
  have hv' : TruncRegular (ball c r) v :=
    ⟨fun z hz => (he z hz).1,by rwa [closure_ball c hr.ne']⟩
  have ht' : EqOn v u (frontier (ball c r)) := by rwa [frontier_ball c hr.ne']
  have hle := hs.compare isOpen_ball isBounded_ball hv' (fun z hz => (he z hz).2.le)
    (fun _ hz => (ht' hz).ge)
  let w := (ball c r).piecewise v u
  have hge (z : ℂ) : u z ≤ w z := by
    by_cases h : z ∈ ball c r
    · simpa [w,h] using hle z h
    · simp [w,h]
  have hw (z) (hz : z ∈ ball c r) : ContDiffAt ℝ ∞ w z ∧ planarLap w z = 0 := by
    have h : w =ᶠ[𝓝 z] v := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      simp [w,hy]
    exact ⟨(he z hz).1.congr_of_eventuallyEq h, (planarLap_congr h).trans (he z hz).2⟩
  refine ⟨w,⟨⟨?_,?_⟩,?_⟩,hge,hw⟩
  · exact ContinuousOn.piecewise (fun _ h => ht' h.2)
      (hv'.cont.mono inter_subset_right) (hu.cont.mono inter_subset_left)
  · intro z hz φ hφ hm
    by_cases h : z ∈ ball c r
    · have hh := planarLap_at_max (((hw z h).1).sub hφ) hm
      rw [planarLap_sub (hw z h).1 hφ,(hw z h).2] at hh
      exact sub_nonpos.mp hh
    · exact hu.test z hz φ hφ (inherits hm (Eventually.of_forall hge) (by simp [w,h]))
  · intro z hz
    have hn : z ∉ ball c r := fun h => (ho.frontier_eq ▸ hz : z ∈ closure D \ D).2
      (hc (ball_subset_closedBall h))
    simpa [w,hn] using hu.boundary z hz

private theorem lap_const (a : ℝ) (z : ℂ) : planarLap (fun _ => a) z = 0 := by
  simpa using planarLap_quadratic a 0 z

private theorem regular_const (a : ℝ) : TruncRegular D (fun _ => a) :=
  ⟨fun _ _ => contDiffAt_const,continuousOn_const⟩

structure Data (D : Set ℂ) (g : ℂ → ℝ) where
  ho : IsOpen D
  hb : Bornology.IsBounded D
  hd : Disks
  M : ℝ
  hM : 0 < M
  bound : ∀ z ∈ frontier D, |g z| ≤ M

variable (A : Data D g)
include A

theorem below : Competitor D g (fun _ => -A.M) :=
  ⟨of_smooth (regular_const _) (fun z _ => (lap_const _ z).ge),
    fun z hz => (abs_le.mp (A.bound z hz)).1⟩

theorem above (h : Competitor D g u) (z : ℂ) (hz : z ∈ D) : u z ≤ A.M :=
  h.compare A.ho A.hb (regular_const _) (fun w _ => (lap_const _ w).le)
    (fun w hw => (h.boundary w hw).trans (abs_le.mp (A.bound w hw)).2) z hz

/-- The envelope uses prescribed values outside the open set. -/
def envelope (D : Set ℂ) (g : ℂ → ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ D then sSup {r | ∃ u, Competitor D g u ∧ u z = r} else g z

theorem le_envelope (h : Competitor D g u) (z : ℂ) (hz : z ∈ D) : u z ≤ envelope D g z := by
  classical
  rw [envelope,if_pos hz]
  refine le_csSup ?_ ⟨u,h,rfl⟩
  refine ⟨A.M,?_⟩
  rintro r ⟨v,hv,rfl⟩
  exact above A hv _ hz

theorem envelope_le (z : ℂ) (hz : z ∈ D) (C : ℝ)
    (h : ∀ u, Competitor D g u → u z ≤ C) : envelope D g z ≤ C := by
  classical
  rw [envelope,if_pos hz]
  refine csSup_le ⟨-A.M,_,below A,rfl⟩ ?_
  rintro r ⟨v,hv,rfl⟩
  exact h v hv

/-- A finite maximum followed by harmonic replacement dominates all the
prescribed competitors and retains uniform two-sided bounds. -/
private theorem dominate (hr : 0 < r) (hc : closedBall c r ⊆ D)
    (u : ℕ → ℂ → ℝ) (hu : ∀ n, Competitor D g (u n)) (n : ℕ) :
    ∃ w, Competitor D g w ∧ (∀ j ≤ n, ∀ z, u j z ≤ w z) ∧
      ∀ z ∈ ball c r, ContDiffAt ℝ ∞ w z ∧ planarLap w z = 0 ∧ |w z| ≤ A.M := by
  have h (m : ℕ) : ∃ v, Competitor D g v ∧ (∀ z, -A.M ≤ v z) ∧
      (∀ j ≤ m, ∀ z, u j z ≤ v z) := by
    induction m with
    | zero =>
      refine ⟨_,(below A).maximum (hu 0),fun _ => le_max_left _ _,?_⟩
      intro j hj z
      rw [Nat.eq_zero_of_le_zero hj]
      exact le_max_right _ _
    | succ m ih =>
      obtain ⟨v,hv,hl,hh⟩ := ih
      refine ⟨_,hv.maximum (hu (m+1)),fun z => (hl z).trans (le_max_left _ _),?_⟩
      intro j hj z
      rcases Nat.eq_or_lt_of_le hj with rfl|hj'
      · exact le_max_right _ _
      · exact (hh j (by omega) z).trans (le_max_left _ _)
  obtain ⟨v,hv,hl,hh⟩ := h n
  obtain ⟨w,hw,hge,hs⟩ := hv.replace A.ho A.hd hr hc
  exact ⟨w,hw,fun j hj z => (hh j hj z).trans (hge z),
    fun z hz => ⟨(hs z hz).1,(hs z hz).2,abs_le.mpr
      ⟨(hl z).trans (hge z),above A hw z (hc (ball_subset_closedBall hz))⟩⟩⟩

/-- Taking the limit on a dense set of pairs of a point and a competitor
value identifies the harmonic limit with the whole envelope. -/
theorem harmonic (z : ℂ) (hz : z ∈ D) :
    ContDiffAt ℝ ∞ (envelope D g) z ∧ planarLap (envelope D g) z = 0 := by
  obtain ⟨ρ,hρ,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (A.ho.mem_nhds hz)
  let B := ball z ρ
  have hi : B ⊆ D := ball_subset_closedBall.trans hc
  have ho : IsOpen B := isOpen_ball
  have hzb : z ∈ B := mem_ball_self hρ
  let G := {p : ℂ × ℝ | p.1 ∈ B ∧ ∃ u, Competitor D g u ∧ u p.1 = p.2}
  haveI : Nonempty G := ⟨⟨(z,-A.M),hzb,_,below A,rfl⟩⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  choose u hu he using fun n => (a n).property.2
  choose v hv hge hs using dominate A hρ hc u hu
  have hb : BoundedTail B v := by
    intro x hx
    refine ⟨A.M,A.hM,?_⟩
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx)] with p hp
    obtain ⟨h₁,h₂,h₃⟩ := hs p.1 p.2 hp
    exact ⟨h₁,h₃,by rw [h₂,abs_zero]; exact A.hM.le⟩
  obtain ⟨σ,F,hσ,hF⟩ := extract ho (fun _ => v) (fun _ => hb)
  let H := F 0
  have hH : Joint B (fun n => v (σ n)) H := hF 0
  have ht (x) (hx : x ∈ B) : Tendsto (fun n => v (σ n) x) atTop (𝓝 (H x)) :=
    (hH.lim _ hx).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hpair (p : G) : p.val.2 ≤ H p.val.1 := by
    refine ha.induction_on (p := fun p : G => p.val.2 ≤ H p.val.1) p ?_ ?_
    · exact isClosed_le continuous_subtype_val.snd
        (hH.cont.comp_continuous continuous_subtype_val.fst (fun p => p.property.1))
    · intro i
      rw [← he i]
      apply ge_of_tendsto (ht _ (a i).property.1)
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
      exact hge _ i hn _
  have heq : envelope D g =ᶠ[𝓝 z] H := by
    filter_upwards [ho.mem_nhds hzb] with x hx
    exact le_antisymm
      (envelope_le A _ (hi hx) _ fun w hw => hpair ⟨(x,w x),hx,w,hw,rfl⟩)
      (le_of_tendsto (ht x hx) (Eventually.of_forall fun n =>
        le_envelope A (hv (σ n)) _ (hi hx)))
  have hb' : BoundedTail B (fun n => v (σ n)) := by
    intro x hx
    obtain ⟨M,hM,hh⟩ := hb _ hx
    exact ⟨M,hM,(hσ.tendsto_atTop.prodMap (tendsto_id (α := ℂ))).eventually hh⟩
  have hl : Joint B (fun n => planarLap (v (σ n))) (fun _ => 0) := by
    refine ⟨continuousOn_const,?_⟩
    intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx)] with p hp
    exact (hs _ _ hp).2.1.symm
  obtain ⟨h₁,h₂⟩ := smooth_limit (v := fun _ n => v (σ n)) (F := fun _ => H)
    (G := fun _ _ => 0) ho (fun _ => hb') (fun _ => hH) (fun _ => hl)
    (fun _ _ _ => contDiffOn_const) 0 z hzb
  exact ⟨h₁.congr_of_eventuallyEq heq,(planarLap_congr heq).trans h₂⟩

theorem boundary (z : ℂ) (hz : z ∈ frontier D) : envelope D g z = g z := by
  classical
  have hn : z ∉ D := (A.ho.frontier_eq ▸ hz : z ∈ closure D \ D).2
  rw [envelope,if_neg hn]

/-- Squeeze the envelope between the two barriers, including points of
the frontier. This gives actual continuity on the closure. -/
theorem continuous (h : HasBarriers D) (hg : ContinuousOn g (frontier D)) :
    ContinuousOn (envelope D g) (closure D) := by
  intro p hp
  by_cases hi : p ∈ D
  · exact (harmonic A p hi).1.continuousAt.continuousWithinAt
  have hpf : p ∈ frontier D := by rw [A.ho.frontier_eq]; exact ⟨hp,hi⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,v,hu,hv,he,ht,hl,hr⟩ := h g hg p hpf _ (half_pos hε)
  have hsub : Competitor D g u :=
    ⟨of_smooth hu (fun z hz => (he z hz).1),fun z hz => (ht z hz).1⟩
  have hl' : g p - ε < u p := by linarith
  have hr' : v p < g p + ε := by linarith
  filter_upwards [self_mem_nhdsWithin, (hu.cont p hp).eventually (lt_mem_nhds hl'),
    (hv.cont p hp).eventually (gt_mem_nhds hr')] with z hz h₁ h₂
  have hpair : u z ≤ envelope D g z ∧ envelope D g z ≤ v z := by
    by_cases hz' : z ∈ D
    · exact ⟨le_envelope A hsub z hz',envelope_le A z hz' _ fun w hw =>
        hw.compare A.ho A.hb hv (fun y hy => (he y hy).2)
          (fun y hy => (hw.boundary _ hy).trans (ht _ hy).2) z hz'⟩
    · have hf : z ∈ frontier D := by rw [A.ho.frontier_eq]; exact ⟨hz,hz'⟩
      rw [boundary A z hf]
      exact ht _ hf
  rw [Real.dist_eq,boundary A p hpf]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Perron

/-- The Perron solution exists on every bounded open set with barriers.
The only local existence input is harmonic extension on a disk. -/
theorem perron {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hd : Perron.Disks) (h : HasBarriers D) : HarmonicDirichlet D := by
  intro g hg
  have hc : IsCompact (frontier D) := hb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hg
  let A : Perron.Data D g := ⟨ho,hb,hd,max M 1,zero_lt_one.trans_le (le_max_right _ _),
    fun z hz => by simpa only [Real.norm_eq_abs] using
      (hM _ hz).trans (le_max_left M 1)⟩
  exact ⟨Perron.envelope D g,⟨fun z hz => (Perron.harmonic A z hz).1,
    Perron.continuous A h hg⟩,fun z hz => Perron.boundary A z hz,
    fun z hz => (Perron.harmonic A z hz).2⟩

end Levi.ConePencil.PlanarPoisson
