import Levi.Background
import Levi.MixedCoefficients

/-!
# The product expansion from the background geometry
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse
open scoped ContDiff Manifold

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ : Operator}
    {n : ℕ}

/-- Smoothness of pullbacks by the first integrals. -/
def SmoothPull (B : Boxes P I) : Prop :=
  ∀ i x, x ∈ (B.e i).source → ∀ g : ℂ → ℝ, ContDiffAt ℝ ∞ g (B.t i x) →
    SmoothScalarAt (fun y => g (B.t i y)) x

namespace Background
variable (D : Background B Δ)

theorem smooth_log (hs : SmoothPull B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ) :
    SmoothScalarAt (frameLog B K D.b i) x :=
  (hs i x hi _ (hl i _ ((offTrace_iff hk.saturated hi).mpr hx)).log_density.2.1).sub
    (D.smooth_b i x hi)

private theorem sum_reaction {w u r : Fin n → ℝ} (a ρ : ℝ) (hw : ∑ l, w l = 1) :
    a * ρ ^ 2 + ∑ l, (w l * (a * (ρ ^ 2 * reaction (u l))) + r l) =
    a * ρ ^ 2 * (∑ l, w l * Real.exp (2 * u l)) + ∑ l, r l := by
  have he (l : Fin n) : w l * (a * (ρ ^ 2 * reaction (u l))) =
      a * ρ ^ 2 * (w l * Real.exp (2 * u l)) - a * ρ ^ 2 * w l := by
    unfold reaction
    ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hw]
  ring

/-- Scalar curvature of the metric in a fixed reference box. The input
identity is for the logarithm itself and is required as a germ. -/
theorem curvature_formula (hs : SmoothPull B)
    (hk : B.atlas.Witness K) (hl : DiskLifting B K) {r : P → ℝ} (hr : SmoothScalarAt r x)
    (hi : x ∈ (B.e i).source) (hx : x ∈ Kᶜ)
    {w : Fin n → P → ℝ} (hw : ∀ l, SmoothScalarAt (w l) x) (hw1 : ∑ l, w l x = 1)
    {H : Fin n → ℂ → ℝ} (hh : ∀ l, ContDiffAt ℝ ∞ (H l) (B.t i x) ∧
      planarLap (H l) (B.t i x) = boxDensity B K i x ^ 2 * reaction (H l (B.t i x)))
    (he : ∀ᶠ y in 𝓝 x, D.b i y + r y = Real.log (boxDensity B K i y) +
      ∑ l, w l y * H l (B.t i y)) :
    D.Q r x = D.a i x * boxDensity B K i x ^ 2 *
      (∑ l, w l x * Real.exp (2 * H l (B.t i x))) +
      ∑ l, (2 * D.mixed i (w l) x (fderiv ℝ (H l) (B.t i x)) +
        H l (B.t i x) * Δ (w l) x) := by
  let g := fun z => Real.log (diskDensity (offTrace B K i) z)
  have hg : ContDiffAt ℝ ∞ g (B.t i x) ∧ planarLap g (B.t i x) = boxDensity B K i x ^ 2 :=
    (hl i _ ((offTrace_iff hk.saturated hi).mpr hx)).log_density.2
  let f := fun l y => w l y * H l (B.t i y)
  have hf : ∀ l, SmoothScalarAt (f l) x :=
    fun l => (hw l).mul (hs i x hi _ (hh l).1)
  have hsum : SmoothScalarAt (fun y => ∑ l, f l y) x :=
    contMDiffAt_finset_sum (fun l _ => hf l)
  have hp (l : Fin n) : Δ (f l) x =
      w l x * (D.a i x * (boxDensity B K i x ^ 2 * reaction (H l (B.t i x)))) +
      (2 * D.mixed i (w l) x (fderiv ℝ (H l) (B.t i x)) + H l (B.t i x) * Δ (w l) x) := by
    unfold f
    rw [D.product _ _ _ hi (hw l) _ (hh l).1,D.pull _ _ hi _ (hh l).1,(hh l).2,add_assoc]
  rw [D.Q_eq hr hi,D.germ _ (fun y => g (B.t i y) + ∑ l, f l y) x he,
    D.add _ _ _ (hs i x hi _ hg.1) hsum,D.pull _ _ hi _ hg.1,hg.2,D.sum hf]
  simp_rw [hp]
  exact sum_reaction (w := fun l => w l x) (u := fun l => H l (B.t i x))
    (r := fun l => 2 * D.mixed i (w l) x (fderiv ℝ (H l) (B.t i x)) +
      H l (B.t i x) * Δ (w l) x) _ _ hw1

end Background
end Levi.CP2
