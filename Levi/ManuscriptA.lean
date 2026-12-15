import Levi.FSMass
import Levi.Combined
import Levi.InfiniteArea
import Levi.Targets

/-!
# Theorem A of the manuscript. Reduction, local area and the final integral

The analytic construction on the complement is a separate problem. The
hypotheses of the last implication describe exactly what must be supplied
to use this integral argument. The preceding local statement on transverse
area has no such hypotheses.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse
open Levi.Complement Levi.Reference Levi.Combined
open scoped ENNReal

variable {I : Type*} {d : ℕ} {B : Boxes P I} {F : Form d} {K : Set P}

theorem Presents.witness_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K := by
  obtain ⟨K,hK,hk⟩ := B.atlas.exists_exceptional (B.atlas.regular_compact_of_leaf hp miss)
  exact ⟨K,hK,B.atlas.exceptional_witness h.singular h.no_compact_leaf hk⟩

local notation "𝔻" => ball (0 : ℂ) 1

theorem trace_disk (B : Boxes P I) (i : I) : B.atlas.trace univ i = 𝔻 := by
  ext t
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    have ht := (B.e i).map_source hx
    rw [B.target] at ht
    exact ht.2
  · intro ht
    have ht' : ((0:ℂ),t) ∈ (B.e i).target := by
      rw [B.target]
      exact ⟨mem_ball_self zero_lt_one, ht⟩
    refine ⟨(B.e i).symm (0,t),⟨(B.e i).map_target ht',mem_univ _⟩,?_⟩
    exact congrArg Prod.snd ((B.e i).right_inv ht')

theorem transverse_open_of_witness (hK : B.atlas.Witness K) (i : I) :
    IsOpen (𝔻 \ B.atlas.trace K i) := by
  rw [← trace_disk B i,← B.atlas.trace_compl hK.saturated]
  exact B.atlas.trace_open hK.compact.isClosed.isOpen_compl i

/-- Lemma 4.1 for an actual transverse section of an invariant set in CP². -/
theorem area_of_witness (hK : B.atlas.Witness K) :
    ∃ i, ∃ p ∈ B.atlas.trace K i, p ∈ 𝔻 ∧
      ∀ V ∈ 𝓝 p, V ⊆ 𝔻 →
        (∫⁻ z in V \ B.atlas.trace K i,
          ENNReal.ofReal (diskDensity (𝔻 \ B.atlas.trace K i) z ^ 2) ∂volume) = ∞ := by
  obtain ⟨x,hx,i,hi,ha⟩ := hK.accumulation
  let p := B.atlas.coord i x
  have hp : p ∈ B.atlas.trace K i := ⟨x,⟨hi,hx⟩,rfl⟩
  have hd : p ∈ 𝔻 := by rw [← trace_disk B i]; exact ⟨x,⟨hi,mem_univ _⟩,rfl⟩
  refine ⟨i,p,hp,hd,fun V hV hsub => transverse_area (D := 2)
    (transverse_open_of_witness hK i) hp ha
    (B.atlas.trace_empty_interior hK.saturated hK.empty_interior i) ?_ hV hsub⟩
  intro z hz
  exact mem_ball.mpr ((dist_triangle z 0 p).trans_lt (by
    rw [dist_comm (0:ℂ) p]
    linarith [mem_ball.mp hd,mem_ball.mp hz]))

/-- A counterexample would exhibit infinite transverse area at an
accumulation point in the regular part of its closure. -/
theorem Presents.infinite_area_of_leaf (h : Presents F B) {p : P} (hp : B.atlas.regular p)
    (miss : ¬ (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty) :
    ∃ K ⊆ closure (B.atlas.leaf p), B.atlas.Witness K ∧
      ∃ i, ∃ q ∈ B.atlas.trace K i, q ∈ 𝔻 ∧
        ∀ V ∈ 𝓝 q, V ⊆ 𝔻 →
          (∫⁻ z in V \ B.atlas.trace K i,
            ENNReal.ofReal (diskDensity (𝔻 \ B.atlas.trace K i) z ^ 2) ∂volume) = ∞ := by
  obtain ⟨K,hS,hK⟩ := h.witness_of_leaf hp miss
  exact ⟨K,hS,hK,area_of_witness hK⟩

/-- Geometric inputs to §§5–6. Partitions consist of pushforwards
of compactly supported coordinate divergences. No zero-integral,
normalization, or global L¹ condition on the combined density is supplied. -/
structure MetricData (K : Set P) (k : ℝ) (R W : Type*)
    [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W] where
  data : Weighted (vol K) R W
  ref : P → ℝ
  vanish : ∀ x ∈ K, ref x = 0
  reference : LocalStokes.Partition fs (fun x => ref x - 2 * (2*k)^2)
  agree : ∀ y, (data.frame y).ref = ref y.val
  χ : ℕ → Domain K → ℝ
  cutoff : ∀ n y, (data.frame y).Cut (χ n y)
  meas : ∀ n, AEStronglyMeasurable (χ n) (vol K)
  range : ∀ n y, χ n y ∈ Set.Icc (0 : ℝ) 1
  limit : ∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1)
  t : ℕ → ℝ
  tpos : ∀ n, 0 ≤ t n
  rate : Tendsto t atTop (𝓝 0)
  derivative : ∀ n y, ‖(data.frame y).ev ((data.frame y).D.d (cutoff n y).χ)‖ ≤ t n * data.m y
  primitive : ∀ n, LocalStokes.Partition (vol K) (fun y => (cutoff n y).exactCoeff)

namespace MetricData
variable {R W : Type*} [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]
    {k : ℝ} (S : MetricData K k R W)

def cuts : Cuts S.data :=
  ⟨S.χ,S.cutoff,S.meas,S.range,S.limit,S.t,S.tpos,S.rate,S.derivative,
    fun n => (S.primitive n).exactIntegral⟩

/-- Equation (6.9), with the curvature normalized as i∂∂̄. -/
theorem final_integral (pde : ∀ y, (S.data.jet y).residual = 0) (hK : IsCompact K) (hk : k ≠ 0) :
    4 * Real.pi^2 * k^2 = (∫ y, (S.data.jet y).density ∂vol K) ∧
    (∫ y, (S.data.jet y).density ∂vol K) ≤ 0 := by
  have hs := hK.isClosed.measurableSet
  have hm : 2*k ≠ 0 := mul_ne_zero two_ne_zero hk
  have G := canonical (mul_pos zero_lt_two (sq_pos_of_ne_zero hm)) S.vanish S.reference.decomposition
  have ir : Integrable (fun y => (S.data.frame y).ref) (vol K) := by
    simp_rw [S.agree]
    exact G.integrable_outside hs
  have norm : (∫ y, (S.data.frame y).ref ∂vol K) = 4 * Real.pi ^ 2 * k^2 := by
    simp_rw [S.agree]
    exact ((FS.modified_integral hm hs S.vanish S.reference.decomposition).trans
      (FS.square_integral (2*k))).trans (curvature_mass k)
  exact ⟨norm.symm.trans (S.data.integral_formula S.cuts pde ir),
    integral_nonpos fun y => (S.data.jet y).sign (pde y)⟩

include S in
theorem square_nonpos (pde : ∀ y, (S.data.jet y).residual = 0) (hK : IsCompact K) : k^2 ≤ 0 := by
  by_cases h : k = 0
  · simp [h]
  obtain ⟨he,hs⟩ := S.final_integral pde hK h
  exact nonpos_of_mul_nonpos_right (he.le.trans hs) (by positivity)

end MetricData
end Levi.CP2
