import Levi.LogModel
import Levi.BoxSmooth

/-!
# Construction of the initial scalar data, §§3–4

For a prescribed smooth background, a partition and liftable disks,
construct the reference metric and both scalar functions. The formulas,
all three limiting and integral estimates of Lemma 3.3, and the comparison
to the projective volume are conclusions.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ : Operator}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {d : ℕ} {F : Form d}

theorem Presents.smoothPull (h : Presents F B) : SmoothPull B :=
  fun _ _ hi _ hg => h.smooth_pull hi hg

namespace Background
variable (D : Background B Δ)

theorem expansion (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    {r : P → ℝ} (hr : ∀ y ∈ Kᶜ, SmoothScalarAt r y) (hi : x ∈ (B.e i).source)
    (A : LogModel B K x i (D.errorLog K i r)) :
    Nonempty (Expansion B K (D.Q r) (D.E r) x i) := by
  obtain ⟨M,hM⟩ := mixed_coefficients
    (Z := fun l => D.mixed i (A.w l)) (d := fun l => Δ (A.w l))
    (fun l => D.mixed_cont _ _ _ hi (A.smooth l x))
    (fun l => (D.smooth _ _ (A.smooth l x)).continuousAt)
  refine ⟨⟨A.m,A.k,A.src,A.T,A.w,fun l => (A.smooth l x).continuousAt,
    D.a i,D.cont_a i _ hi,D.pos i _ hi,
    fun l y => D.mixed i (A.w l) y (fderiv ℝ (A.T l).logRatio (B.t i y)),
    fun l => Δ (A.w l),M,?_,A.weights.filter_mono nhdsWithin_le_nhds,?_,?_⟩⟩
  · exact (hM.filter_mono nhdsWithin_le_nhds).mono (fun _ hy l => hy l _)
  · filter_upwards [A.formula,eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((B.e i).open_source.mem_nhds hi)] with y hf hy hyi
    rw [E,D.mass_eq i _ hyi]
    apply frame_length (boxDensity_pos hk hyi hy)
    unfold errorLog at hf
    linarith only [hf]
  · have ht : ContinuousAt (B.t i) x := ((B.e i).continuousAt hi).snd
    have hu : ∀ᶠ y in 𝓝 x, ∀ l, B.t i y ∈ (A.T l).common :=
      eventually_all.mpr fun l => ht.preimage_mem_nhds
        ((A.T l).common_open.mem_nhds ((A.T l).center_mem hi (A.src l)))
    have hf := eventually_eventually_nhds.mpr (eventually_inf_principal.mp A.formula)
    filter_upwards [eventually_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
      A.weights.filter_mono nhdsWithin_le_nhds,hf.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds ((B.e i).open_source.mem_nhds hi)]
      with y hy hu' hw hf' hyi
    apply D.curvature_formula h.smoothPull hk hl (hr y hy) hyi hy
      (w := A.w) (fun l => A.smooth l y) hw.2 (H := fun l => (A.T l).logRatio)
      (fun l => (A.T l).equation hl ⟨hu' l,(offTrace_iff hk.saturated hyi).mpr hy⟩)
    filter_upwards [hf',hk.compact.isClosed.isOpen_compl.mem_nhds hy] with z hz hz'
    exact (sub_eq_iff_eq_add'.mp (hz hz'))

def reference (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) : ReferenceData B K where
  Q := D.Q (D.offset K j χ)
  E := D.E (D.offset K j χ)
  smooth y hy := (D.smooth_trace y).add
    (D.smooth _ _ (D.smooth_offset h.smoothPull hk hl A y hy))
  continuous := D.cont_E (D.smooth_offset h.smoothPull hk hl A)
  nonneg y _ := mul_nonneg (D.nonneg y) (Real.exp_pos _).le
  expansion _ hx _ hi := by
    obtain ⟨L⟩ := D.log_model hk A hx hi
    exact D.expansion h hk hl (D.smooth_offset h.smoothPull hk hl A) hi L

def initial (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) : Initial B K :=
  (D.reference h hk hl A).initial h hk hl

include D in
theorem exists_initial (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K) :
    Nonempty (Initial B K) := by
  obtain ⟨_,_,_,A⟩ := exists_boxPartition hk
  exact ⟨D.initial h hk hl A⟩

end Background
end Levi.CP2
