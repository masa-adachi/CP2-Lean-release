import Levi.PencilDirichlet
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Reduction to the harmonic Dirichlet problem on the planar truncations

Finite sums of real exponentials of linear functions form a separating
algebra. Every member has an explicit smooth Laplacian primitive on the
whole plane. Approximate the forcing uniformly by this algebra, correct
the boundary by harmonic functions, and use quadratic comparison to pass
to a uniform limit. The interior graph theorem recovers the Poisson equation.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse PlanarCompact
open scoped ContDiff

namespace PlanarPoisson

variable {K D : Set ℂ} {u v f g : ℂ → ℝ}

private def linear (a b : ℝ) : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM

private theorem apply_linear (a b : ℝ) (z : ℂ) :
    linear a b z = a * z.re + b * z.im := rfl

private theorem lap_exp (c a b : ℝ) (x : ℂ) :
    planarLap (fun z => c * Real.exp (linear a b z)) x =
      c * (a^2 + b^2) * Real.exp (linear a b x) := by
  let L := linear a b
  have dd (w : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => c * Real.exp (L z)) y w) x w =
        c * (Real.exp (L x) * L w) * L w := by
    have he : (fun y => fderiv ℝ (fun z => c * Real.exp (L z)) y w) =
        (fun y => c * (Real.exp (L y) * L w)) := by
      funext y
      rw [(L.hasFDerivAt.exp.const_mul c).fderiv]
      rfl
    rw [he,((L.hasFDerivAt.exp.mul_const (L w)).const_mul c).fderiv]
    simp
    ring
  rw [planarLap,dd,dd]
  simp only [L,apply_linear,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring

private theorem lap_sum {x : ℂ} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    planarLap (fun z => u z + v z) x = planarLap u x + planarLap v x := by
  have h := planarLap_sub (hu.add hv) hv
  simp only [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

private inductive ExpSum (K : Set ℂ) : (K → ℝ) → Prop
  | term (c a b : ℝ) : ExpSum K (fun z => c * Real.exp (linear a b z.val))
  | add {f g : K → ℝ} : ExpSum K f → ExpSum K g → ExpSum K (fun z => f z + g z)

private theorem ExpSum.mul {p q : K → ℝ} (hp : ExpSum K p) (hq : ExpSum K q) :
    ExpSum K (fun z => p z * q z) := by
  induction hp with
  | add _ _ h₁ h₂ => simp only [add_mul]; exact h₁.add h₂
  | term c a b =>
    induction hq with
    | add _ _ h₁ h₂ => simp only [mul_add]; exact h₁.add h₂
    | term d a' b' =>
      convert ExpSum.term (K := K) (c*d) (a+a') (b+b') using 1
      funext z
      have he : linear (a+a') (b+b') z.val = linear a b z.val + linear a' b' z.val := by
        simp only [apply_linear]
        ring
      rw [he,Real.exp_add]
      ring

private theorem ExpSum.primitive {p : K → ℝ} (hp : ExpSum K p) :
    ∃ u : ℂ → ℝ, (∀ z, ContDiffAt ℝ ∞ u z) ∧ ∀ x : K, planarLap u x.val = p x := by
  induction hp with
  | add _ _ h₁ h₂ =>
    obtain ⟨u,hu,he⟩ := h₁
    obtain ⟨v,hv,hf⟩ := h₂
    exact ⟨fun z => u z + v z,fun z => (hu z).add (hv z),
      fun x => by rw [lap_sum (hu _) (hv _),he x,hf x]⟩
  | term c a b =>
    by_cases h : a^2 + b^2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      refine ⟨fun z => 0 + c/4 * ‖z‖^2, fun _ => contDiffAt_const.add
        (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ)), fun x => ?_⟩
      rw [planarLap_quadratic]
      simp [apply_linear,ha,hb]
      ring
    · refine ⟨fun z => (c/(a^2+b^2)) * Real.exp (linear a b z),
        fun _ => contDiffAt_const.mul (linear a b).contDiff.contDiffAt.exp,fun x => ?_⟩
      rw [lap_exp,div_mul_cancel₀ _ h]

private def algebra (K : Set ℂ) : Subalgebra ℝ C(K, ℝ) where
  carrier := {p | ExpSum K p}
  add_mem' := fun h k => ExpSum.add h k
  mul_mem' := fun h k => ExpSum.mul h k
  algebraMap_mem' c := by
    change ExpSum K (fun _ => c)
    simpa [apply_linear] using ExpSum.term (K := K) c 0 0

private theorem separates (K : Set ℂ) : (algebra K).SeparatesPoints := by
  intro x y hxy
  by_contra h
  have he (a b : ℝ) : linear a b x.val = linear a b y.val := by
    apply Real.exp_injective
    by_contra hn
    apply h
    let E : C(K,ℝ) := ⟨fun z => 1 * Real.exp (linear a b z.val),
      continuous_const.mul (((linear a b).continuous.comp continuous_subtype_val).rexp)⟩
    exact ⟨_,⟨E,ExpSum.term (K := K) 1 a b,rfl⟩,by simpa [E] using hn⟩
  exact hxy (Subtype.ext (Complex.ext (by simpa [apply_linear] using he 1 0)
    (by simpa [apply_linear] using he 0 1)))

/-- All continuous forcings on a compact set can be approximated by
Laplacians of globally smooth functions. -/
theorem approximate (hc : IsCompact K) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ → ℝ, (∀ z, ContDiffAt ℝ ∞ u z) ∧ ∀ z ∈ K, |planarLap u z - f z| < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨p,hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (algebra K) (separates K) (fun z : K => f z.val)
    (continuousOn_iff_continuous_restrict.mp hf) ε hε
  obtain ⟨u,hu,he⟩ := ExpSum.primitive (show ExpSum K p.val from p.property)
  refine ⟨u,hu,fun z hz => ?_⟩
  simpa only [← he ⟨z,hz⟩,Real.norm_eq_abs] using hp ⟨z,hz⟩

/-- Ordinary harmonic boundary value problem. -/
def HarmonicDirichlet (D : Set ℂ) : Prop :=
  ∀ g : ℂ → ℝ, ContinuousOn g (frontier D) → ∃ u,
    TruncRegular D u ∧ EqOn u g (frontier D) ∧ ∀ w ∈ D, planarLap u w = 0

private theorem approximate_on_domain (hb : Bornology.IsBounded D)
    (h : HarmonicDirichlet D) (hf : TruncRegular D f) (hg : ContinuousOn g (frontier D))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u, TruncRegular D u ∧ EqOn u g (frontier D) ∧ ∀ z ∈ D, |planarLap u z - f z| < ε := by
  obtain ⟨u,hu,he⟩ := approximate hb.isCompact_closure hf.cont hε
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  obtain ⟨v,hv,hg',he'⟩ := h _ (hg.sub hc.continuousOn)
  refine ⟨fun z => v z + u z,⟨fun z hz => (hv.smooth z hz).add (hu z),
    hv.cont.add hc.continuousOn⟩,fun z hz => ?_,fun z hz => ?_⟩
  · simp only [hg' hz,sub_add_cancel]
  · rw [lap_sum (hv.smooth z hz) (hu z),he' _ hz,zero_add]
    exact he _ (subset_closure hz)

/-- Joint convergence on the open set from uniform convergence there. -/
private theorem joint {u : ℕ → ℂ → ℝ} (ho : IsOpen D) (hc : ContinuousOn f D)
    (hu : TendstoUniformlyOn u f atTop D) : Joint D u f := by
  refine ⟨hc,?_⟩
  intro x hx
  have ht := (hc.continuousAt (ho.mem_nhds hx)).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)),
    tendsto_snd.eventually (ho.mem_nhds hx),Metric.tendsto_nhds.mp ht _ (half_pos hε)]
      with p hp hq hr
  exact (dist_triangle _ (f p.2) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt (hp _ hq)) hr).trans_eq (add_halves ε))

/-- The closed graph statement on the plane for a prescribed smooth limit forcing. -/
theorem limit_solution {v : ℕ → ℂ → ℝ} (ho : IsOpen D) (hf : TruncRegular D f)
    (hc : ContinuousOn u D) (hs : ∀ n, ∀ z ∈ D, ContDiffAt ℝ ∞ (v n) z)
    (hu : TendstoUniformlyOn v u atTop D)
    (hl : TendstoUniformlyOn (fun n => planarLap (v n)) f atTop D)
    (z) (hz : z ∈ D) :
    ContDiffAt ℝ ∞ u z ∧ planarLap u z = f z := by
  have hv := joint ho hc hu
  have hg := joint ho (hf.cont.mono subset_closure) hl
  have hb : BoundedTail D v := by
    intro x hx
    let M := |u x| + |f x| + 1
    have hM : 0 < M := by unfold M; positivity
    refine ⟨M,hM,?_⟩
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx),
      (hv.lim x hx).abs.eventually (gt_mem_nhds (show |u x| < M by
        unfold M; linarith [abs_nonneg (f x)])),
      (hg.lim x hx).abs.eventually (gt_mem_nhds (show |f x| < M by
        unfold M; linarith [abs_nonneg (u x)]))] with p hp hq hr
    exact ⟨hs _ _ hp,hq.le,hr.le⟩
  exact smooth_limit (v := fun _ => v) (F := fun _ => u) (G := fun _ => f) ho
    (fun _ => hb) (fun _ => hv) (fun _ => hg) (fun n _ _ w hw => ((hf.smooth w hw).of_le
      (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt) 0 z hz

/-- Uniform convergence from geometric bounds on successive differences. -/
theorem converge {v : ℕ → ℂ → ℝ} {M : ℝ}
    (h : ∀ n : ℕ, ∀ z ∈ K, dist (v n z) (v (n+1) z) ≤ M * (1/2)^n) :
    ∃ u, TendstoUniformlyOn v u atTop K := by
  let H := fun z => limUnder atTop (fun n => v n z)
  have ht (z) (hz : z ∈ K) : Tendsto (fun n => v n z) atTop (𝓝 (H z)) :=
    (cauchySeq_of_le_geometric _ _ one_half_lt_one (fun n => h n z hz)).tendsto_limUnder
  refine ⟨H,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => M * (1/2)^n / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      one_half_lt_one).const_mul M).div_const (1 - 1/2)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one
    (fun i => h i z hz) (ht z hz) n).trans_lt hn

/-- From harmonic to Poisson Dirichlet, with no smoothness of the frontier
required beyond the original harmonic solvability. -/
theorem HarmonicDirichlet.poisson (h : HarmonicDirichlet D) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hg : ContinuousOn g (frontier D)) : SolvableAt D g 0 := by
  intro f hf
  choose v hr ht he using fun n : ℕ => approximate_on_domain hb h hf hg
    (show (0:ℝ) < (1/2)^n by positivity)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hd (n : ℕ) (z) (hz : z ∈ closure D) :
      dist (v n z) (v (n+1) z) ≤ R^2 * (1/2)^n := by
    by_cases hi : z ∈ D
    · rw [Real.dist_eq,mul_comm]
      refine quadratic_bound (c := fun _ => 0) (u := fun w => v n w - v (n+1) w) ho hb
        (fun _ _ => le_rfl) (fun w hw => ((hr _).smooth w hw).sub ((hr _).smooth w hw))
        (by positivity) hR ?_ ?_ z hi
      · intro w hw
        rw [planarLap_sub ((hr _).smooth w hw) ((hr _).smooth w hw),zero_mul,sub_zero]
        have h₁ := abs_lt.mp (he n w hw)
        have h₂ := abs_lt.mp (he (n+1) w hw)
        rw [pow_succ] at h₂
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · intro p hp
        have H := (((hr n).cont.sub (hr (n+1)).cont) p
          (frontier_subset_closure hp)).mono subset_closure
        rw [show (0 : ℝ) = v n p - v (n+1) p from by rw [ht _ hp,ht _ hp,sub_self]]
        exact H
    · have hz' : z ∈ frontier D := by rw [ho.frontier_eq]; exact ⟨hz,hi⟩
      rw [ht _ hz',ht _ hz',dist_self]
      positivity
  obtain ⟨u,hu⟩ := converge hd
  have hc := hu.continuousOn (Eventually.of_forall fun n => (hr n).cont)
  have hl : TendstoUniformlyOn (fun n => planarLap (v n)) f atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn w hw
    rw [dist_comm,Real.dist_eq]
    exact (he n w hw).trans hn
  have heq := limit_solution ho hf (hc.mono subset_closure) (fun n => (hr n).smooth)
    (hu.mono subset_closure) hl
  refine ⟨u,⟨fun z hz => (heq z hz).1,hc⟩,?_,fun z hz => by simpa using (heq z hz).2⟩
  intro z hz
  exact tendsto_nhds_unique (hu.tendsto_at (frontier_subset_closure hz))
    (tendsto_const_nhds.congr (fun n => (ht n hz).symm))

end PlanarPoisson

/-- Section 2 from ordinary harmonic extension on the bounded truncations. -/
theorem ConeCollar.solve_of_harmonic {D : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ}
    (C : ConeCollar D P g) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (solver : ∀ n, PlanarPoisson.HarmonicDirichlet (C.truncate (ε n))) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D, |H z - g z| ≤ b * C.y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D := by
  apply C.solve_of_poisson ho hb hp ε hε hzero
  intro n
  apply (solver n).poisson (C.open_truncate ho _) (hb.subset fun _ hz => hz.1)
  intro z hz
  exact (C.smooth z (C.closure_truncate ho hb (hε n)
    (frontier_subset_closure hz))).continuousAt.continuousWithinAt

end Levi.ConePencil
