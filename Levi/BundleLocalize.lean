import Levi.BundleExact
import Levi.BundleFlux
import Levi.BundleEstimate
import Levi.BundlePatch

/-! # The derivative of a localized primitive and finite additivity -/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {x : P} {v : Vec}

variable {g w : P → ℝ}

def part (w : P → ℝ) (X : Vec → Vec → Vec → Vec → ℂ) (v p q r : Vec) : ℂ :=
  (w (point v) : ℂ) * X v p q r

def integrand (w : P → ℝ) (X : Vec → Vec → Vec → Vec → ℂ) (D g : P → ℝ) (x : P) :=
  w x * (D x - g x) + fluxAt w X x

theorem part_div (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hg : Glued (referenceB h j χ) (referenceB h j χ) g)
    (hw : ∀ x, SmoothScalarAt w x) (m : Fin 3) (z : PlanePair) (hx : (chart m).symm z ∈ Kᶜ) :
    coordDiv m (part w (totalXi h K j χ u)) z =
      chartDensity z * integrand w (totalXi h K j χ u) (density F (correctedLog h K j χ u)) g
        ((chart m).symm z) := by
  have hp : point (rep m z) = (chart m).symm z := point_eq (rep_ne m z)
  have hs := totalXi_smooth h hk A hu (rep_ne m z) (by rwa [hp])
  unfold part
  rw [coordDiv_weight m hs (hw _),exact_chart h hk A hu hg m z hx,flux_chart h hk A hu hw m z hx,
    integrand]
  ring

theorem part_smooth (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hw : ∀ x, SmoothScalarAt w x) (m : Fin 3) (z : PlanePair) (hx : (chart m).symm z ∈ Kᶜ)
    (p q r : Vec) :
    ContDiffAt ℝ ∞ (fun v => part w (totalXi h K j χ u) v p q r) (rep m z) := by
  have hp : point (rep m z) = (chart m).symm z := point_eq (rep_ne m z)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (smooth_lift (rep_ne m z) (hw _))).mul
    (totalXi_smooth h hk A hu (rep_ne m z) (by rwa [hp]) p q r)

theorem sum_limit {M : P → ℝ} (hc : IsClosed K) (c : MetricCutoffs K M)
    {W : Fin 3 → P → ℝ} (hW : ∀ i x, SmoothScalarAt (W i) x) (h1 : ∀ x, ∑ i, W i x = 1)
    {X : Vec → Vec → Vec → Vec → ℂ} {D : P → ℝ}
    (hf : ∀ i, ContinuousOn (integrand (W i) X D g) Kᶜ)
    (hl : ∀ i, Tendsto (fun n => ∫ x, c.cut n x * integrand (W i) X D g x ∂fs) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, c.cut n x * (D x - g x) ∂fs) atTop (𝓝 0) := by
  have he (n : ℕ) : (∫ x, c.cut n x * (D x - g x) ∂fs) =
      ∑ i, ∫ x, c.cut n x * integrand (W i) X D g x ∂fs := by
    rw [← integral_finset_sum Finset.univ (fun i _ => (cut_product_continuous hc c (hf i) n
      ).integrable_of_hasCompactSupport (μ := fs) (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [← Finset.mul_sum]
    simp only [integrand,Finset.sum_add_distrib,← Finset.sum_mul,h1,flux_sum hW h1,one_mul,add_zero]
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hl i)

end Levi.CP2.Bundle
