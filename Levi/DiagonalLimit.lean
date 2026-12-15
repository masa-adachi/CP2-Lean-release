import Levi.LimitEnergy

/-!
# Local convergence along an exhaustion

On the open complement the early Dirichlet solutions may have been
extended by zero. Their gradients may jump at the boundary of their
individual domains. We need equicontinuity only for a tail about each
point. Its starting index may depend on both the point and the tolerance.
-/
noncomputable section

namespace Levi.Dirichlet
open Filter Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {f : ℕ → X → Y}

/-- Local control of the oscillation of all sufficiently late terms. -/
def TailEquicontinuous (f : ℕ → X → Y) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, dist (f n y) (f n x) < ε

theorem TailEquicontinuous.subseq (h : TailEquicontinuous f)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TailEquicontinuous (fun n => f (φ n)) := by
  intro x ε hε
  obtain ⟨U,hU,hu⟩ := h x ε hε
  exact ⟨U,hU,hφ.tendsto_atTop.eventually hu⟩

theorem TailEquicontinuous.cauchy (h : TailEquicontinuous f) {s : Set X} (hs : Dense s)
    (hc : ∀ x ∈ s, CauchySeq (fun n => f n x)) (x : X) :
    CauchySeq (fun n => f n x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨U,hU,hu⟩ := h x (ε/3) hp
  obtain ⟨z,hz,hzs⟩ := mem_closure_iff_nhds.mp (hs x) U hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (hc z hzs) (ε/3) hp
  refine ⟨max N M,fun m hm n hn => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  apply lt_of_le_of_lt (dist_triangle4 _ (f m z) (f n z) _)
  rw [dist_comm (f m x)]
  linarith only [hN m hm₁ z hz,hN n hn₁ z hz,hM m hm₂ n hn₂]

theorem TailEquicontinuous.locally_uniform (h : TailEquicontinuous f) {u : X → Y}
    (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Continuous u ∧ TendstoLocallyUniformly f u atTop := by
  have hb (x : X) (ε : ℝ) (hp : 0 < ε) :
      ∃ U ∈ 𝓝 x, (∀ y ∈ U, dist (u y) (u x) ≤ ε) ∧
        ∀ᶠ n in atTop, ∀ y ∈ U, dist (f n y) (f n x) < ε := by
    obtain ⟨U,hU,ht⟩ := h x ε hp
    exact ⟨U,hU,fun y hy => le_of_tendsto ((hu y).dist (hu x))
      (ht.mono fun _ hn => (hn y hy).le),ht⟩
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨U,hU,hm,_⟩ := hb x (ε/2) (half_pos hε)
    filter_upwards [hU] with y hy
    exact (hm y hy).trans_lt (half_lt_self hε)
  · refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
    have hp : 0 < ε/3 := by positivity
    obtain ⟨U,hU,hm,ht⟩ := hb x (ε/3) hp
    refine ⟨U,hU,?_⟩
    filter_upwards [ht,Metric.tendsto_nhds.mp (hu x) (ε/3) hp] with n hn hx y hy
    apply lt_of_le_of_lt (dist_triangle4 _ (u x) (f n x) _)
    rw [dist_comm (u x),dist_comm (f n x) (f n y)]
    linarith only [hm y hy,hn y hy,hx]

/-- Simultaneous extraction for any finite packet of scalar data, e.g.
the value and the norm of the gradient. No nested choice of subsequences
is required. Countability of a dense set suffices. -/
theorem TailEquicontinuous.extract [TopologicalSpace.SeparableSpace X] [CompleteSpace Y]
    (h : TailEquicontinuous f)
    (hc : ∀ x, ∃ t : Set Y, IsCompact t ∧ ∀ n, f n x ∈ t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : X → Y, Continuous u ∧
      TendstoLocallyUniformly (fun n => f (φ n)) u atTop ∧
      ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (u x)) := by
  obtain ⟨s,count,hs⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable s := count.to_subtype
  choose t ht hf using hc
  let v : ℕ → s → Y := fun n x => f n x
  have hp := isCompact_pi_infinite (s := fun x : s => t x.val) fun x => ht x.val
  obtain ⟨w,_,φ,hφ,hw⟩ := hp.tendsto_subseq (x := v) fun n y => hf y.val n
  have h' := h.subseq hφ
  have hc' : ∀ x ∈ s, CauchySeq (fun n => f (φ n) x) :=
    fun x hx => (tendsto_pi_nhds.mp hw (⟨x,hx⟩ : s)).cauchySeq
  choose u hu using fun x => cauchySeq_tendsto_of_complete (h'.cauchy hs hc' x)
  exact ⟨φ,hφ,u,(h'.locally_uniform hu).1,(h'.locally_uniform hu).2,hu⟩

end Levi.Dirichlet
