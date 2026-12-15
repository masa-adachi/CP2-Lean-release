import Levi.DiagonalLimit

/-!
# Simultaneous local uniform limits in countably many spaces

This permits different open charts for the source and multilinear tensor
spaces of unbounded order for the target. Only finite-dimensional spaces
at each fixed order will be used.
-/
noncomputable section
namespace Levi.Dirichlet
open Filter Topology Set Metric

variable {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace.SeparableSpace (X i)]
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)]

theorem simultaneous_extraction {f : ∀ i, ℕ → X i → Y i}
    (h : ∀ i, TailEquicontinuous (f i))
    (hc : ∀ i x, ∃ t : Set (Y i), IsCompact t ∧ ∀ n, f i n x ∈ t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ u : X i → Y i, Continuous u ∧
      TendstoLocallyUniformly (fun n => f i (φ n)) u atTop ∧
      ∀ x, Tendsto (fun n => f i (φ n) x) atTop (𝓝 (u x)) := by
  choose s count hs using fun i => TopologicalSpace.exists_countable_dense (X i)
  letI : ∀ i, Countable (s i) := fun i => (count i).to_subtype
  choose t ht hf using hc
  let v : ℕ → (a : Σ i, s i) → Y a.1 := fun n a => f a.1 n a.2.val
  have hp := isCompact_pi_infinite (X := fun a : Σ i, s i => Y a.1)
    (s := fun a => t a.1 a.2.val) fun a => ht _ _
  obtain ⟨w,_,φ,hφ,hw⟩ := hp.tendsto_subseq (x := v) fun n a => hf _ _ n
  refine ⟨φ,hφ,fun i => ?_⟩
  have h' := (h i).subseq hφ
  have hc' : ∀ x ∈ s i, CauchySeq (fun n => f i (φ n) x) :=
    fun x hx => (tendsto_pi_nhds.mp hw (⟨i,⟨x,hx⟩⟩ : Σ j, s j)).cauchySeq
  choose u hu using fun x => cauchySeq_tendsto_of_complete (h'.cauchy (hs i) hc' x)
  exact ⟨u,(h'.locally_uniform hu).1,(h'.locally_uniform hu).2,hu⟩

end Levi.Dirichlet
