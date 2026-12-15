import Levi.BundleEstimate
import Levi.BundleXiBasic
import Levi.BundleAlt

/-!
# The cutoff flux in projective coordinates

The derivative of a scalar lifted from projective space is horizontal
and invariant. Its wedge with the primitive therefore descends by the
same contraction as a curvature square. The sum of these fluxes for a
partition of unity vanishes since the sum of the derivatives is zero.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff

def fluxAt (f : P → ℝ) (X : Vec → Vec → Vec → Vec → ℂ) (x : P) :=
  contract (liftP x) (flux (f ∘ point) X (liftP x))

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u w : P → ℝ} {v : Vec} {c : ℂ}

theorem scalar_scale (hw : ∀ x, SmoothScalarAt w x) (hv : v ≠ 0) (hc : c ≠ 0) (p : Vec) :
    fderiv ℝ (w ∘ point) (c • v) (c • p) = fderiv ℝ (w ∘ point) v p := by
  let L := c • ContinuousLinearMap.id ℝ Vec
  have ha : DifferentiableAt ℝ (w ∘ point) (L v) :=
    (smooth_lift (smul_ne_zero hc hv) (hw _)).differentiableAt (by simp)
  have he : (w ∘ point) ∘ L =ᶠ[𝓝 v] w ∘ point := by
    filter_upwards [isOpen_ne.mem_nhds hv] with y hy
    exact congrArg w (point_scale hy hc)
  exact DFunLike.congr_fun ((ha.hasFDerivAt.comp v L.hasFDerivAt).fderiv.symm.trans
    he.fderiv_eq) p

theorem scalar_radial (hw : ∀ x, SmoothScalarAt w x) (hv : v ≠ 0) (c : ℂ) :
    fderiv ℝ (w ∘ point) v (c • v) = 0 := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hL : L 1 = v := one_smul ℂ v
  have hd : DifferentiableAt ℝ (w ∘ point) (L 1) := by
    rw [hL]
    exact (smooth_lift hv (hw _)).differentiableAt (by simp)
  have he : (w ∘ point) ∘ L =ᶠ[𝓝 1] fun _ => w (point v) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    exact congrArg w (point_scale hv hz)
  have hh := (hd.hasFDerivAt.comp 1 L.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (w (point v)) 1).congr_of_eventuallyEq he)
  rw [hL] at hh
  exact DFunLike.congr_fun hh c

theorem flux_point (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hw : ∀ x, SmoothScalarAt w x) (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    fluxAt w (totalXi h K j χ u) (point v) =
      contract v (flux (w ∘ point) (totalXi h K j χ u) v) := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [fluxAt,he]
  apply contract_rescale _ (flux (w ∘ point) (totalXi h K j χ u) (c • v)) (topAlt_flux _ _ _ _ _ _)
  intro p q r s
  simp only [flux,scalar_scale hw hv hc,totalXi_scale h hk A hu hv hx hc]

theorem flux_chart (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hw : ∀ x, SmoothScalarAt w x) (m : Fin 3) (z : PlanePair) (hx : (chart m).symm z ∈ Kᶜ) :
    (sample (flux (w ∘ point) (totalXi h K j χ u) (rep m z)) (m+1) (m+2)).re =
      chartDensity z * fluxAt w (totalXi h K j χ u) ((chart m).symm z) := by
  have hv := rep_ne m z
  have he : point (rep m z) = (chart m).symm z := point_eq hv
  rw [← he] at hx ⊢
  have hr (c : ℂ) (a b e : Vec) :
      flux (w ∘ point) (totalXi h K j χ u) (rep m z) (c • rep m z) a b e = 0 := by
    simp only [flux,scalar_radial hw hv,totalXi_radial h hk A hu hv hx,
      Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,add_zero]
  have hz : chart m (point (rep m z)) = z :=
    he ▸ (chart m).right_inv (show z ∈ (chart m).target from mem_univ _)
  rw [flux_point h hk A hu hw hv hx,
    ← contract_chart hv (flux (w ∘ point) (totalXi h K j χ u) (rep m z)) (topAlt_flux _ _ _ _ _ _) hr m
    (rep_self m z),hz,mul_comm]

theorem flux_sum {w : Fin 3 → P → ℝ} (hw : ∀ i x, SmoothScalarAt (w i) x)
    (hs : ∀ x, ∑ i, w i x = 1) (X : Vec → Vec → Vec → Vec → ℂ) (x : P) :
    ∑ i, fluxAt (w i) X x = 0 := by
  let v := liftP x
  have hd (i : Fin 3) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (w i ∘ point) v :=
    (smooth_lift (liftP_ne x) (hw i _)).differentiableAt (by simp)
  have hd0 (p : Vec) : ∑ i, (fderiv ℝ (w i ∘ point) v p : ℂ) = 0 := by
    have he : (fun y : Vec => ∑ i, (w i ∘ point) y) = fun _ => (1:ℝ) :=
      funext fun y => hs (point y)
    have h0 := congrArg (fun f : Vec → ℝ => fderiv ℝ f v p) he
    simp only [fderiv_sum hd,fderiv_const,ContinuousLinearMap.sum_apply,
      Pi.zero_apply,ContinuousLinearMap.zero_apply] at h0
    rw [← Complex.ofReal_sum,h0,Complex.ofReal_zero]
  have hf (p q r s : Vec) : ∑ i, flux (w i ∘ point) X v p q r s = 0 := by
    simp only [flux,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,hd0,zero_mul,add_zero,sub_zero]
  have he (k l : Fin 3) : ∑ i, (sample (flux (w i ∘ point) X v) k l).re = 0 := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re (hf _ _ _ _)
  change ∑ i, weight v ^ 2 / 2 * ∑ k, ∑ l, (sample (flux (w i ∘ point) X v) k l).re = 0
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => he k l

theorem flux_cont (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hw : ∀ x, SmoothScalarAt w x) :
    ContinuousOn (fluxAt w (totalXi h K j χ u)) Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply descend_cont
  intro y hy he
  subst x
  let X := totalXi h K j χ u
  have hd (p : Vec) : ContinuousAt (fun t => (fderiv ℝ (w ∘ point) t p : ℂ)) y :=
    Complex.continuous_ofReal.continuousAt.comp
      (((smooth_lift hy (hw _)).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).continuousAt
  have hX (p q r : Vec) : ContinuousAt (fun t => X t p q r) y :=
    (totalXi_smooth h hk A hu hy hx p q r).continuousAt
  have hf (p q r s : Vec) : ContinuousAt (fun t => flux (w ∘ point) X t p q r s) y :=
    ((((hd p).mul (hX q r s)).sub ((hd q).mul (hX p r s))).add
      ((hd r).mul (hX p q s))).sub ((hd s).mul (hX p q r))
  have hs (k l : Fin 3) :
      ContinuousAt (fun t => (sample (flux (w ∘ point) X t) k l).re) y :=
    Complex.continuous_re.continuousAt.comp (hf _ _ _ _)
  have hsum (f : Fin 3 → Vec → ℝ) (hf : ∀ i, ContinuousAt (f i) y) :
      ContinuousAt (fun t => ∑ i, f i t) y :=
    tendsto_finset_sum (f := f) (a := fun i => f i y) _ (fun i _ => hf i)
  have hc : ContinuousAt (fun t => contract t (flux (w ∘ point) X t)) y :=
    (((weight_smooth y).continuousAt.pow 2).div_const 2).mul
      (hsum (fun k t => ∑ l, (sample (flux (w ∘ point) X t) k l).re)
        (fun k => hsum _ (hs k)))
  apply hc.congr
  filter_upwards [isOpen_ne.mem_nhds hy,(continuousAt_point hy).eventually
    (hk.compact.isClosed.isOpen_compl.eventually_mem hx)] with t ht ht'
  exact (flux_point h hk A hu hw ht ht').symm

end Levi.CP2.Bundle
