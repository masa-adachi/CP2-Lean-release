import Levi.PencilCompact

/-!
# Removing the shift in the linear Dirichlet input

The quadratic comparison estimate is uniform for all nonnegative shifts.
A small increase in the shift is therefore a contraction in the sup norm.
The planar Laplacian graph argument upgrades the uniform limit to a smooth
interior solution. Finitely many increases reach any prescribed shift.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse PlanarCompact
open scoped ContDiff

variable {D : Set ℂ} {g f : ℂ → ℝ} {k d R : ℝ}

/-- Solvability at a *single* fixed shift. At zero this is the ordinary
Poisson problem with boundary value g. -/
def SolvableAt (D : Set ℂ) (g : ℂ → ℝ) (k : ℝ) : Prop :=
  ∀ f : ℂ → ℝ, TruncRegular D f → ∃ u, TruncRegular D u ∧ EqOn u g (frontier D) ∧
    ∀ w ∈ D, planarLap u w - k * u w = f w

namespace SolvableAt

private theorem uniform_limit (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hR : ∀ w ∈ D, ‖w‖ ≤ R) (hk : 0 ≤ k) (hd : 0 ≤ d) (hsmall : d * R^2 ≤ 2)
    (v : ℕ → ℂ → ℝ) (hr : ∀ n, TruncRegular D (v n))
    (hg : ∀ n, EqOn (v n) g (frontier D))
    (he : ∀ n, ∀ w ∈ D, planarLap (v (n+1)) w - k * v (n+1) w = f w + d * v n w) :
    ∃ H, TendstoUniformlyOn v H atTop (closure D) := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.bddAbove_image (((hr 0).cont.sub (hr 1).cont).abs)
  let C := max M 0
  have hc : 0 ≤ C := le_max_right _ _
  have hdiff (n : ℕ) (z : ℂ) (hz : z ∈ closure D) :
      dist (v n z) (v (n+1) z) ≤ C * (1/2)^n := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero,mul_one,Real.dist_eq]
      exact (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    | succ n ih =>
      by_cases hi : z ∈ D
      · let B := d * (C * (1/2)^n) / 4
        have hB : 0 ≤ B := by unfold B; positivity
        rw [Real.dist_eq]
        refine le_trans (quadratic_bound (c := fun _ => k)
          (u := fun w => v (n+1) w - v (n+1+1) w) ho hb (fun _ _ => hk)
          (fun w hw => ((hr _).smooth w hw).sub ((hr _).smooth w hw)) hB hR ?_ ?_ z hi) ?_
        · intro w hw
          rw [planarLap_sub ((hr _).smooth w hw) ((hr _).smooth w hw)]
          rw [show planarLap (v (n+1)) w - planarLap (v (n+1+1)) w -
              k * (v (n+1) w - v (n+1+1) w) = d * (v n w - v (n+1) w)
              by linarith only [he n w hw,he (n+1) w hw],abs_mul,abs_of_nonneg hd,← Real.dist_eq]
          exact (mul_le_mul_of_nonneg_left (ih _ (subset_closure hw)) hd).trans_eq
            (by unfold B; ring)
        · intro p hp
          have ht := (((hr (n+1)).cont.sub (hr (n+1+1)).cont) p
            (frontier_subset_closure hp)).mono subset_closure
          rw [show (0 : ℝ) = v (n+1) p - v (n+1+1) p from by rw [hg _ hp,hg _ hp,sub_self]]
          exact ht
        · have hL := mul_le_mul_of_nonneg_right hsmall
            (show 0 ≤ C * (1/2)^n by positivity)
          unfold B
          rw [pow_succ _ n]
          linarith
      · have hz' : z ∈ frontier D := by rw [ho.frontier_eq]; exact ⟨hz,hi⟩
        rw [hg _ hz',hg _ hz',dist_self]
        positivity
  let H := fun z => limUnder atTop (fun n => v n z)
  have ht (z) (hz : z ∈ closure D) : Tendsto (fun n => v n z) atTop (𝓝 (H z)) :=
    (cauchySeq_of_le_geometric _ _ one_half_lt_one (fun n => hdiff n z hz)).tendsto_limUnder
  refine ⟨H,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C * (1/2)^n / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      one_half_lt_one).const_mul C).div_const (1 - 1/2)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one
    (fun i => hdiff i z hz) (ht z hz) n).trans_lt hn

private theorem limit_solves (ho : IsOpen D) (hf : TruncRegular D f)
    (v : ℕ → ℂ → ℝ) (hr : ∀ n, TruncRegular D (v n))
    (he : ∀ n, ∀ w ∈ D, planarLap (v (n+1)) w - k * v (n+1) w = f w + d * v n w)
    {H : ℂ → ℝ} (hH : TendstoUniformlyOn v H atTop (closure D)) (z : ℂ) (hz : z ∈ D) :
    ContDiffAt ℝ ∞ H z ∧ planarLap H z - (k+d) * H z = f z := by
  have hc := hH.continuousOn (Eventually.of_forall fun n => (hr n).cont)
  have hu : Joint D v H := by
    refine ⟨hc.mono subset_closure,?_⟩
    intro x hx
    have hxc : closure D ∈ 𝓝 x := mem_of_superset (ho.mem_nhds hx) subset_closure
    have ht := (hc.continuousAt hxc).tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp hH _ (half_pos hε)),
      tendsto_snd.eventually hxc,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with p hp hq hr
    exact (dist_triangle _ (H p.2) _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt (hp _ hq)) hr).trans_eq (add_halves ε))
  have hv : Joint D (fun n => v (n+1)) H :=
    ⟨hu.cont,fun x hx => (hu.lim x hx).comp
      ((tendsto_add_atTop_nat 1).prodMap (tendsto_id (α := ℂ)))⟩
  let G := fun w => f w + d * H w + k * H w
  have hl : Joint D (fun n => planarLap (v (n+1))) G := by
    refine ⟨((hf.cont.mono subset_closure).add (continuousOn_const.mul hu.cont)).add
      (continuousOn_const.mul hu.cont),?_⟩
    intro x hx
    have h₁ := (hf.smooth x hx).continuousAt.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))
    apply ((h₁.add ((hu.lim x hx).const_mul d)).add ((hv.lim x hx).const_mul k)).congr'
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx)] with p hp
    exact (eq_sub_iff_add_eq.mp (he p.1 p.2 hp).symm)
  have hb : BoundedTail D (fun n => v (n+1)) := by
    intro x hx
    let M := |H x| + |G x| + 1
    have hM : 0 < M := by unfold M; positivity
    refine ⟨M,hM,?_⟩
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx),
      (hv.lim x hx).abs.eventually (gt_mem_nhds (show |H x| < M by
        unfold M; linarith [abs_nonneg (G x)])),
      (hl.lim x hx).abs.eventually (gt_mem_nhds (show |G x| < M by
        unfold M; linarith [abs_nonneg (H x)]))] with p hp hq hr'
    exact ⟨(hr _).smooth _ hp,hq.le,hr'.le⟩
  obtain ⟨hs,heq⟩ := smooth_limit (v := fun _ n => v (n+1)) (F := fun _ => H)
    (G := fun _ => G) ho (fun _ => hb) (fun _ => hv) (fun _ => hl) (fun n h _ => by
      have hs : ContDiffOn ℝ n f D := fun w hw => ((hf.smooth w hw).of_le
        (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      exact (hs.add (contDiffOn_const.mul (h 0))).add (contDiffOn_const.mul (h 0))) 0 z hz
  exact ⟨hs,by rw [heq]; unfold G; ring⟩

/-- A continuation step with radius independent of the current shift. -/
theorem increase (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hR : ∀ w ∈ D, ‖w‖ ≤ R) (hk : 0 ≤ k) (hd : 0 ≤ d) (hsmall : d * R^2 ≤ 2)
    (h : SolvableAt D g k) : SolvableAt D g (k+d) := by
  intro f hf
  unfold SolvableAt at h
  choose! A ha hg he using h
  let rhs := fun (u : ℂ → ℝ) w => f w + d * u w
  have hr {u} (hu : TruncRegular D u) : TruncRegular D (rhs u) :=
    ⟨fun w hw => (hf.smooth w hw).add (contDiffAt_const.mul (hu.smooth w hw)),
      hf.cont.add (continuousOn_const.mul hu.cont)⟩
  let v := fun n : ℕ => (A ∘ rhs)^[n] (A f)
  have vs (n : ℕ) : v (n+1) = A (rhs (v n)) := Function.iterate_succ_apply' _ _ _
  have hs (n : ℕ) : TruncRegular D (v n) := by
    induction n with
    | zero => exact ha _ hf
    | succ n ih => rw [vs]; exact ha _ (hr ih)
  have ht (n : ℕ) : EqOn (v n) g (frontier D) := by
    cases n with
    | zero => exact hg _ hf
    | succ n => rw [vs]; exact hg _ (hr (hs n))
  have hl (n : ℕ) (w) (hw : w ∈ D) :
      planarLap (v (n+1)) w - k * v (n+1) w = f w + d * v n w := by
    rw [vs]
    exact he _ (hr (hs n)) _ hw
  obtain ⟨H,hH⟩ := uniform_limit ho hb hR hk hd hsmall v hs ht hl
  have heq := limit_solves ho hf v hs hl hH
  refine ⟨H,⟨fun w hw => (heq w hw).1,hH.continuousOn
    (Eventually.of_forall fun n => (hs n).cont)⟩,?_,fun w hw => (heq w hw).2⟩
  intro w hw
  exact tendsto_nhds_unique (hH.tendsto_at (frontier_subset_closure hw))
    (tendsto_const_nhds.congr (fun n => (ht n hw).symm))

/-- Linear continuation from the Poisson problem, with no assumptions on
the shape of the bounded domain. -/
theorem of_zero (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (h : SolvableAt D g 0) (hk : 0 < k) : SolvableAt D g k := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨N,hN⟩ := exists_nat_gt (k*R^2)
  have hpos : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  let δ := k / (N:ℝ)
  have hd : 0 ≤ δ := (div_pos hk hpos).le
  have hsmall : δ * R^2 ≤ 2 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith
  have hi (n : ℕ) : SolvableAt D g (n*δ) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.increase ho hb hR (by positivity) hd hsmall
  simpa only [δ,mul_div_cancel₀ _ hpos.ne'] using hi N

/-- Choose solvers simultaneously for all positive shifts. -/
theorem shifted (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (h : SolvableAt D g 0) : Nonempty (ShiftedDirichlet D g) := by
  have H := fun k (hk : 0 < k) => h.of_zero ho hb hk
  unfold SolvableAt at H
  choose! A hr hg he using H
  exact ⟨⟨A,hr,hg,he⟩⟩

end SolvableAt

/-- Section 2 with only ordinary Poisson solvability on truncations. -/
theorem ConeCollar.solve_of_poisson {P : ℂ → ℂ} (C : ConeCollar D P g)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (solver : ∀ n, SolvableAt (C.truncate (ε n)) g 0) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D, |H z - g z| ≤ b * C.y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D :=
  C.solve_of_linear ho hb hp ε hε hzero fun n => Classical.choice
    ((solver n).shifted (C.open_truncate ho _) (hb.subset fun _ hz => hz.1))

end Levi.ConePencil
