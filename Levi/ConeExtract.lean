import Levi.ConeResidual
import Levi.FlatCompact

/-!
# Descending a locally uniform subsequential limit

Every lifted approximant is constant on each projective fiber. Uniqueness
of the pointwise limit preserves this property. Thus choosing any lift
of a projective point gives the same limiting value on the complement.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.FlowBox
open scoped ContDiff

theorem ApproxFamily.extract {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K}
    (A : ApproxFamily S) (h : GradientBound) (hc : IsClosed K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : P → ℝ, ContinuousOn (u ∘ point) (coneOpen K) ∧
      TendstoLocallyUniformlyOn (fun n => A.lifted (φ n)) (u ∘ point) atTop (coneOpen K) := by
  have hs (n : ℕ) (v : Vec) (hv : v ∈ coneOpen K) : ContDiffAt ℝ ∞ (A.lifted n) v :=
    smooth_lift hv.1 (A.smooth n _)
  obtain ⟨φ,hφ,f,hf,ht⟩ := flat_extract h (cone_isOpen hc) hs
    (C := A.C) (fun n v _ => A.bounded n (point v)) (fun _ hv => A.lap_bound hc hv)
  let u := f ∘ liftP
  have he : EqOn f (u ∘ point) (coneOpen K) := by
    intro v hv
    have hw : liftP (point v) ∈ coneOpen K :=
      ⟨liftP_ne _, by rw [point_liftP]; exact hv.2⟩
    have hw' : Tendsto (fun n => A.lifted (φ n) v) atTop (𝓝 (f (liftP (point v)))) := by
      simpa only [lifted,Function.comp_apply,point_liftP] using ht.tendsto_at hw
    exact tendsto_nhds_unique (ht.tendsto_at hv) hw'
  exact ⟨φ,hφ,u,hf.congr he.symm,ht.congr_right he⟩

end Levi.CP2.ConeMetric
