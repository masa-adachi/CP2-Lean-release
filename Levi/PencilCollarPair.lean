import Levi.PencilMotionDensity
import Levi.PencilSecant
import Levi.PencilHeight

/-!
# The homogeneous collar equation for both moving parameters

Two transported logarithms have the same curvature coefficient and
the same singular boundary profile as the reference density. Their
difference quotient therefore satisfies the homogeneous secant equation
and has zero trace on the real boundary for each admissible increment.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse Levi.CP2
open scoped ContDiff

variable {D : Set ℂ}

structure HeightRegions.CollarPair (Y : HeightRegions D) (g : ℂ → ℝ) : Prop where
  collar_smooth : ∀ w ∈ Y.collar, ContDiffAt ℝ ∞ g w
  collar_equation : ∀ w ∈ Y.collar, ∃ c : ℝ, 0 ≤ c ∧ planarLap g w = c * g w
  trace : ∀ w ∈ frontier D, Tendsto g (𝓝[Y.collar] w) (𝓝 0)
  edge_cont : ∀ w, Y.y w = 3 → ContinuousAt g w

namespace SolvedPencil

variable {d : ℕ} {F : Form d} {M : Set P} {z a : ℂ} {Y : HeightRegions D}
    (S : SolvedPencil F M)
    (A : CollarMotion (omittedFamily F a (S.localU a)) (omittedReal M a) z (frontier D))

theorem collar_pair (e : ℂ) (hM : IsClosed M) (hcenter : point ![0,0,1] ∉ M)
    (hz : z ∉ badParameters F M) (hk : IsClosed (badParameters F M))
    (hD : ∀ w ∈ D, omittedPoint z a w ∉ M)
    (hE : ∀ w ∈ frontier D, omittedPoint z a w ∈ M) (hY : Y.Adapted A.W) :
    ∀ᶠ p in paramFilter z, Y.CollarPair (fiberQuot A.logDensity e p) := by
  have h₁ : Tendsto Prod.fst (paramFilter z) (𝓝 z) := tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℂ ℝ) (paramFilter z) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₃ : Tendsto (fun p : ℂ × ℝ => p.1 + p.2 • e) (paramFilter z) (𝓝 z) := by
    simpa using h₁.add (h₂.smul_const e)
  have hgood : ∀ᶠ t in 𝓝 z, t ∈ ball z A.r ∧ t ∉ badParameters F M :=
    (eventually_mem_set.mpr (ball_mem_nhds z A.pos)).and
      (eventually_mem_set.mpr (hk.isOpen_compl.mem_nhds hz))
  filter_upwards [h₁.eventually hgood,h₃.eventually hgood] with p hp hq
  have he (w : ℂ) (hw : w ∈ D) (hy : Y.y w ≤ 3) := by
    have h := hY.near w hw hy
    have h₀ := S.motion_curvature A hM hp.1 hp.2 h (hD w hw)
    have h₁ := S.motion_curvature A hM hq.1 hq.2 h (hD w hw)
    exact secant_collar (U := A.logDensity) (p := p) (e := e) h₀.1 h₁.1 h₀.2 h₁.2
  refine ⟨fun w hw => (he w (Y.collar_inside hw) hw.2.le).1,
    fun w hw => (he w (Y.collar_inside hw) hw.2.le).2,?_,?_⟩
  · intro w hw
    have h₀ := S.motion_trace A hcenter hz hp.1 hp.2 (A.covers hw) (hE w hw)
    have h₁ := S.motion_trace A hcenter hz hq.1 hq.2 (A.covers hw) (hE w hw)
    have ht := ((h₁.sub h₀).const_mul p.2⁻¹).mono_left
      (nhdsWithin_mono w (show Y.collar ⊆ {v | omittedPoint z a v ∉ M} from
        fun v hv => hD v (Y.collar_inside hv)))
    rw [sub_zero,mul_zero] at ht
    exact ht.congr (fun v => by simp only [fiberQuot,paramQuot,sub_sub_sub_cancel_right])
  · intro w hw
    have hd := (Y.positive w).mpr (by rw [hw]; norm_num)
    exact (he w hd hw.le).1.continuousAt

end SolvedPencil
end Levi.ConePencil
