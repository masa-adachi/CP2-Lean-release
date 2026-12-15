import Levi.Source

/-!
# Finite smooth partitions on the flow boxes of the projective plane

Use compactness once to select actual chart indices and a second time
to enlarge the compact set inside the covered region. The sum therefore
equals one on a neighborhood, even at points outside the closed set. The
local index set uses closed supports so that all omitted summands vanish
on a common neighborhood and all retained boxes contain the base point.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {n : ℕ}
  {i : Fin n → I} {χ : Fin n → P → ℝ}

/-- A finite family of smooth weights indexed by selected flow boxes. -/
structure BoxPartition (B : Boxes P I) (K : Set P) {n : ℕ}
    (i : Fin n → I) (χ : Fin n → P → ℝ) : Prop where
  smooth : ∀ j, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (χ j)
  range : ∀ j x, χ j x ∈ Icc (0:ℝ) 1
  sub : ∀ j, tsupport (χ j) ⊆ (B.e (i j)).source
  sum : ∀ᶠ x in 𝓝ˢ K, ∑ j, χ j x = 1

theorem boxPartition_of_cover (hc : IsCompact K)
    (hs : K ⊆ ⋃ j, (B.e (i j)).source) :
    ∃ χ : Fin n → P → ℝ, BoxPartition B K i χ := by
  let U (j : Fin n) := (B.e (i j)).source
  have ho : ∀ j, IsOpen (U j) := fun j => (B.e (i j)).open_source
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hc (isOpen_iUnion ho) hs
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ)
    hL.isClosed U ho hLU
  refine ⟨fun j => w j,fun j => (w j).contMDiff,
    fun j x => ⟨w.nonneg j x,w.le_one j x⟩,hw,?_⟩
  filter_upwards [subset_interior_iff_mem_nhdsSet.mp hKL] with x hx
  exact (finsum_eq_sum_of_fintype (fun j => w j x)).symm.trans (w.sum_eq_one hx)

/-- Neither saturation nor empty interior is needed for the construction. -/
theorem exists_boxPartition_regular (hc : IsCompact K)
    (hr : ∀ ⦃x⦄, x ∈ K → B.atlas.regular x) :
    ∃ (n : ℕ) (i : Fin n → I) (χ : Fin n → P → ℝ), BoxPartition B K i χ := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i => (B.e i).source)
    (fun i => (B.e i).open_source) (fun x hx => mem_iUnion.mpr (hr hx))
  let i := fun j => (s.equivFin.symm j).val
  refine ⟨s.card,i,boxPartition_of_cover hc ?_⟩
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨s.equivFin ⟨j,hj⟩,by simpa only [i,Equiv.symm_apply_apply] using h⟩

theorem exists_boxPartition (hK : B.atlas.Witness K) :
    ∃ (n : ℕ) (i : Fin n → I) (χ : Fin n → P → ℝ), BoxPartition B K i χ :=
  exists_boxPartition_regular hK.compact hK.regular

namespace BoxPartition
variable (A : BoxPartition B K i χ)

include A in
theorem localize {x : P} (hx : x ∈ K) :
    ∃ s : Finset (Fin n), (∀ j, j ∈ s ↔ x ∈ tsupport (χ j)) ∧
      (∀ j ∈ s, x ∈ (B.e (i j)).source) ∧
      ∀ᶠ y in 𝓝 x, (∑ j ∈ s, χ j y) = 1 ∧ ∀ j ∉ s, χ j y = 0 := by
  classical
  let s := Finset.univ.filter (fun j => x ∈ tsupport (χ j))
  have hs (j : Fin n) : j ∈ s ↔ x ∈ tsupport (χ j) := by simp [s]
  refine ⟨s,hs,fun j hj => A.sub j ((hs j).mp hj),?_⟩
  have hz : ∀ᶠ y in 𝓝 x, ∀ j ∉ s, χ j y = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ s
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    · exact (not_mem_tsupport_iff_eventuallyEq.mp (mt (hs j).mpr hj)).mono fun _ h _ => h
  filter_upwards [hz,eventually_nhdsSet_iff_forall.mp A.sum x hx] with y hy he
  exact ⟨(Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hy j hj)).trans he,hy⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- This global sum uses arbitrary values for the local functions outside
the chart. The values are multiplied by zero there. -/
def average (χ : Fin n → P → ℝ) (f : Fin n → P → V) (x : P) : V :=
  ∑ j, χ j x • f j x

variable {f : Fin n → P → V}

include A in
theorem smooth_average
    (hf : ∀ j, ∀ y ∈ (B.e (i j)).source ∩ Kᶜ,
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (f j) y) :
    ∀ y ∈ Kᶜ, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (average χ f) y := by
  intro y hy
  apply contMDiffAt_finset_sum (f := fun j x => χ j x • f j x)
  intro j _
  by_cases hj : y ∈ tsupport (χ j)
  · exact (A.smooth j y).smul (hf j y ⟨A.sub j hj,hy⟩)
  · refine (contMDiffAt_const (c := (0:V))).congr_of_eventuallyEq ?_
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hj] with x hx
    exact (congrArg (fun r : ℝ => r • f j x) hx).trans (zero_smul ℝ (f j x))

include A in
/-- In the chart of a reference section the difference of the weighted
average and the reference is the weighted sum of differences. -/
theorem local_average_sub (f : Fin n → P → V) (r : P → V) {x : P} (hx : x ∈ K) :
    ∃ s : Finset (Fin n), (∀ j, j ∈ s ↔ x ∈ tsupport (χ j)) ∧
      (∀ j ∈ s, x ∈ (B.e (i j)).source) ∧
      ∀ᶠ y in 𝓝 x, average χ f y - r y = ∑ j ∈ s, χ j y • (f j y - r y) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := A.localize hx
  refine ⟨s,h₁,h₂,?_⟩
  filter_upwards [h₃] with y hy
  have he : (∑ j ∈ s, χ j y • f j y) = average χ f y := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j _ hj
    rw [hy.2 j hj,zero_smul]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hy.1,one_smul,he]

include A in
/-- The value estimate for the correction vᵢ in Lemma 3.3. There is no
need for any of the individual logarithmic lengths to have a finite limit. -/
theorem tendsto_average_sub {r : P → V} {x : P} (hx : x ∈ K)
    (h : ∀ j, x ∈ (B.e (i j)).source →
      Tendsto (fun y => f j y - r y) (𝓝[Kᶜ] x) (𝓝 0)) :
    Tendsto (fun y => average χ f y - r y) (𝓝[Kᶜ] x) (𝓝 0) := by
  obtain ⟨s,_,hs,he⟩ := A.local_average_sub f r hx
  have ht (j : Fin n) (hj : j ∈ s) :
      Tendsto (fun y => χ j y • (f j y - r y)) (𝓝[Kᶜ] x) (𝓝 0) := by
    simpa only [smul_zero] using
      ((A.smooth j x).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Kᶜ))).smul
        (h j (hs j hj))
  have ht' := tendsto_finset_sum (a := fun _ => (0:V)) s ht
  rw [Finset.sum_const_zero] at ht'
  exact ht'.congr' ((eventually_nhdsWithin_of_eventually_nhds he).mono fun _ hy => hy.symm)

end BoxPartition
end Levi.CP2
