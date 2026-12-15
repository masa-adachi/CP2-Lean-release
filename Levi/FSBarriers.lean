import Levi.ApproxMean
import Levi.ConeDensity
import Levi.ConePolyPoisson

/-!
# Uniform Poisson approximation on CP² and the two barriers

Polynomial sources can be inverted exactly up to a constant. The
Fubini–Study divergence identity controls the constant. The strict gaps
in the prescribed sources absorb the remaining uniform error.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Dirichlet Levi.Reference
open scoped ContDiff Manifold

theorem approximate_continuous (h : P → ℝ) (hh : Continuous h)
    (hm : (∫ x, h x ∂fs) = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ ψ : P → ℝ, (∀ x, SmoothScalarAt ψ x) ∧
      ∀ (C : ℝ) (x : P), |lap (fun y => ψ y - C) x + h x| < ε := by
  obtain ⟨n,f,hf,hn⟩ := polynomial_dense h hh (show 0 < ε / 3 by positivity)
  obtain ⟨ψ,c,hs,hl⟩ := hf.poisson
  exact ⟨ψ,hs,approx_mean hh hm he hn hs hl⟩

theorem approximate : ApproxPoisson 𝓘(ℝ, ℂ × ℂ) fs lap :=
  fun h hh hm => approximate_continuous h hh.continuous hm

theorem barriers {I : Type*} {B : Boxes P I} {K : Set P} (S : Initial B K)
    (hk : B.atlas.Witness K) : Barriers S lap :=
  paired_barriers_approx hk.compact.isClosed S.smooth S.continuous S.nonneg S.growth
    S.ratio (S.nonintegrable hk) approximate

end Levi.CP2.ConeMetric
