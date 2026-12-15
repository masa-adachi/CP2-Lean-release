import Levi.BundleXi
import Levi.BundleTorsion

/-!
# Cancellation in the primitive near the exceptional set

The corrected and reference connections use the same transition from an
adapted frame. Their difference is proportional to the defining covector.
Both curvatures have this covector as a factor, so the middle pairing in
the primitive vanishes. The torsion identity then replaces the first
curvature by the defect.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {i : I} {v : Vec}

theorem reference_factor (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hs : ∑ l, χ l (point v) = 1) :
    ∃ c : ℂ, ∀ w : Vec,
      (dc ((background h).b i ∘ point) - referenceShift h j χ) v w = c * beta F v w := by
  obtain ⟨c,_,hc⟩ := box_beta h hv hi
  refine ⟨verticalCoeff (baseLog h i) (blend B j χ i) (box B i v) * c,fun w => ?_⟩
  rw [reference_local h A hv hi hs,vertical_eq]
  change verticalCoeff (baseLog h i) (blend B j χ i) (box B i v) *
    (fderiv ℝ (box B i) v w).2 = _
  rw [hc,mul_assoc]

theorem reference_dOne_factor (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source)
    (hs : ∀ᶠ y in 𝓝 (point v), ∑ l, χ l y = 1) :
    ∃ R : Vec → ℂ, ∀ a b : Vec,
      dOne (referenceB h j χ) v a b = R a * beta F v b - R b * beta F v a := by
  obtain ⟨c,_,hc⟩ := box_beta h hv hi
  have hq : ContDiffAt ℝ ∞ (baseLog h i) (box B i v) := baseLog_smooth h hi
  have hg : ContDiffAt ℝ ∞ (blend B j χ i) (box B i v) := blend_smooth h A hi
  refine ⟨fun a => fderiv ℝ (verticalCoeff (baseLog h i) (blend B j χ i)) (box B i v)
    (fderiv ℝ (box B i) v a) * c,fun a b => ?_⟩
  rw [reference_vertical h A hv hi hs,vertical_dOne hq hg,hc,hc,mul_assoc,mul_assoc]

theorem star_sub_reference (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∑ l, χ l (point v) = 1) :
    ∃ c : ℂ, ∀ w : Vec,
      (dc (potential (twist d) (correctedLog h K j χ u)) - liftedEta h K j χ u -
        referenceB h j χ) v w = c * beta F v w := by
  obtain ⟨s,hS⟩ := star_point h hk A hu hv hi hx hs
  obtain ⟨t,hT⟩ := reference_factor h A hv hi hs
  have hr : DifferentiableAt ℝ (correctedLog h K j χ u ∘ point) v :=
    (smooth_lift hv (correctedLog_smooth h hk A hu hx)).differentiableAt (by simp)
  have hb := (smooth_lift hv ((background h).smooth_b i _ hi)).differentiableAt (by simp)
  have hm := (model_smooth (twist d) hv).differentiableAt (by simp)
  refine ⟨s-t,fun w => ?_⟩
  have he : dc (fun y => ((background h).b i ∘ point) y + (correctedLog h K j χ u ∘ point) y)
      v w - liftedEta h K j χ u v w = s * beta F v w := hS w
  rw [dc_add hb hr,ContinuousLinearMap.add_apply] at he
  rw [sub_mul,← he,← hT w]
  simp only [referenceB,canonical,potential,Pi.sub_apply,ContinuousLinearMap.sub_apply]
  change dc (fun y => model (twist d) y + (correctedLog h K j χ u ∘ point) y) v w -
    liftedEta h K j χ u v w - _ = _
  rw [dc_add hm hr,ContinuousLinearMap.add_apply]
  ring

theorem cs_common_factor {a b : One Vec} {g R : Vec → ℂ} {c : ℂ}
    (ha : ∀ w : Vec, a v w = c * g w)
    (hb : ∀ p q : Vec, dOne b v p q = R p * g q - R q * g p) (p q r : Vec) :
    cs a b v p q r = 0 := by
  simp only [cs,alt,ha,hb]
  ring

theorem xi_cancel {a b : One Vec} {L : Vec → ℝ}
    (hA : DifferentiableAt ℝ (dc L) v) (ha : DifferentiableAt ℝ a v)
    (hS : ∀ p q r, cs (dc L - a - b) (dc L - a) v p q r = 0)
    (hB : ∀ p q r, cs (dc L - a - b) b v p q r = 0)
    (ht : ∀ p q, torsion F L v p q = a v p * beta F v q - a v q * beta F v p)
    (p q r : Vec) :
    xi F L a b v p q r =
      -2 * alt (fun w => a v w) (defect F L v) p q r + cs a a v p q r := by
  simp only [xi,hS,hB]
  simp only [cs,alt,psiTerm,defect,dOne_sub hA ha,ContinuousLinearMap.sub_apply,ht]
  ring

theorem cancellation_at (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) (hx : point v ∈ Kᶜ)
    (hs : ∀ᶠ y in 𝓝 (point v), ∑ l, χ l y = 1) (p q r : Vec) :
    totalXi h K j χ u v p q r =
      -2 * alt (fun w => liftedEta h K j χ u v w)
        (defect F (potential (twist d) (correctedLog h K j χ u)) v) p q r +
      cs (liftedEta h K j χ u) (liftedEta h K j χ u) v p q r := by
  obtain ⟨c,hc⟩ := star_sub_reference h hk A hu hv hi hx hs.self_of_nhds
  obtain ⟨R,hR⟩ := star_at h hk A hu hv hi hx hs
  obtain ⟨T,hT⟩ := reference_dOne_factor h A hv hi hs
  have hL : ContDiffAt ℝ ∞ (potential (twist d) (correctedLog h K j χ u)) v :=
    (model_smooth (twist d) hv).add (smooth_lift hv (correctedLog_smooth h hk A hu hx))
  exact xi_cancel ((dc_smooth hL).differentiableAt (by simp))
    ((lifted_smooth h hk A hu v hv hx).differentiableAt (by simp))
    (cs_common_factor hc hR) (cs_common_factor hc hT)
    (torsion_at h hk A hu hv hi hx hs.self_of_nhds) p q r

theorem cancellation_near (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, ∀ v : Vec, v ≠ 0 → point v = y → ∀ p q r : Vec,
      totalXi h K j χ u v p q r =
        -2 * alt (fun w => liftedEta h K j χ u v w)
          (defect F (potential (twist d) (correctedLog h K j χ u)) v) p q r +
        cs (liftedEta h K j χ u) (liftedEta h K j χ u) v p q r := by
  apply eventually_inf_principal.mpr
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨i,hi⟩ := hk.regular hx
  filter_upwards [(B.e i).open_source.eventually_mem hi,
    (eventually_nhdsSet_iff_forall.mp A.sum x hx).eventually_nhds]
    with y hi' hs hy v hv he
  subst y
  exact cancellation_at h hk A hu hv hi' hy hs

end Levi.CP2.Bundle
