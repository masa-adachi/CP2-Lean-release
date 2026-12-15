import Levi.MetricExpansion

/-!
# Local form of the reference logarithm
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ : Operator}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

structure LogModel (B : Boxes P I) (K : Set P) (x : P) (i : I) (v : P → ℝ) where
  m : ℕ
  k : Fin m → I
  src : ∀ l, x ∈ (B.e (k l)).source
  T : ∀ l, Transition B K i (k l) x
  w : Fin m → P → ℝ
  smooth : ∀ l, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ (w l)
  weights : ∀ᶠ y in 𝓝 x, (∀ l, 0 ≤ w l y) ∧ ∑ l, w l y = 1
  formula : ∀ᶠ y in 𝓝[Kᶜ] x, v y = ∑ l, w l y * (T l).logRatio (B.t i y)

namespace Background
variable (D : Background B Δ)

def offset (K : Set P) (j : Fin n → I) (χ : Fin n → P → ℝ) :=
  BoxPartition.average χ (fun l => frameLog B K D.b (j l))

def errorLog (K : Set P) (i : I) (r : P → ℝ) (y : P) :=
  D.b i y + r y - Real.log (boxDensity B K i y)

theorem smooth_offset (hs : SmoothPull B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) : ∀ y ∈ Kᶜ, SmoothScalarAt (D.offset K j χ) y :=
  A.smooth_average (fun _ _ hy => D.smooth_log hs hk hl hy.1 hy.2)

theorem log_model (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    Nonempty (LogModel B K x i (D.errorLog K i (D.offset K j χ))) := by
  obtain ⟨m,k,w,hk',hw,hu⟩ := A.germ (frameLog B K D.b) (frameLog B K D.b i) hx
  let T := fun l => Classical.choice (transition_exists hk.saturated hi (hk' l))
  have he : ∀ᶠ y in 𝓝[Kᶜ] x, ∀ l, frameLog B K D.b (k l) y - frameLog B K D.b i y =
      (T l).logRatio (B.t i y) :=
    eventually_all.mpr fun l => (T l).frame_change hk hi (hk' l) (D.log_change (T l) hi (hk' l))
  refine ⟨⟨m,k,hk',T,w,hw,hu.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩⟩
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,he] with y hy hy'
  have hz := hy.2.2
  simp_rw [hy'] at hz
  unfold errorLog offset
  rw [hz,frameLog]
  ring

end Background
end Levi.CP2
