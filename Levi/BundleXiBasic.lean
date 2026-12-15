import Levi.BundleXi
import Levi.BundleContinuity
import Levi.BundleRadial

/-!
# Descent of the combined primitive

Under a change of homogeneous representative, the exponential factor
cancels the two homogeneous factors in the torsion term. In the
Chern–Simons pairings the logarithmic radial parts of the two connections
cancel. This gives a horizontal invariant three-form on the punctured cone.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff ComplexConjugate

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {v : Vec} {c : ℂ}

private theorem torsion_scalar (F : Form d) (L : Vec → ℝ) (v : Vec) (c : ℂ) (p q : Vec) :
    torsion F L v (c • p) (c • q) = c^2 * torsion F L v p q := by
  have h := (beta_regular F v).differentiableAt (by simp)
  have hr := h.restrictScalars ℝ
  have h₁ (s t : Vec) : fderiv ℝ (beta F) v s (c • t) = c * fderiv ℝ (beta F) v s t := by
    have hd (w : Vec) : fderiv ℝ (fun y => beta F y w) v s = fderiv ℝ (beta F) v s w := by
      rw [fderiv_clm_apply hr (differentiableAt_const w)]
      simp
    have he : (fun y => beta F y (c • t)) = fun y => c * beta F y t :=
      funext (fun y => beta_smul F y c t)
    have ht : DifferentiableAt ℝ (fun y => beta F y t) v := hr.clm_apply (differentiableAt_const t)
    rw [← hd,he,fderiv_const_mul ht,ContinuousLinearMap.smul_apply,smul_eq_mul,hd]
  have h₂ (s t : Vec) : fderiv ℝ (beta F) v (c • s) (c • t) = c^2 * fderiv ℝ (beta F) v s t := by
    rw [h₁,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    change c * fderiv ℂ (beta F) v (c • s) t = c^2 * fderiv ℂ (beta F) v s t
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]
  simp only [torsion,dOne,ContinuousLinearMap.sub_apply,ContinuousLinearMap.flip_apply,h₂,
    dc_smul,beta_smul]
  ring

theorem psi_scale (F : Form d) {g : P → ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (hg : SmoothScalarAt g (point v)) (p q r : Vec) :
    psiTerm F (potential (twist d) g) (c • v) (c • p) (c • q) (c • r) =
      psiTerm F (potential (twist d) g) v p q r := by
  let L := potential (twist d) g
  have ht (s t : Vec) : torsion F L (c • v) (c • s) (c • t) =
      c^(d+2) * torsion F L v s t := by
    rw [torsion_hom F hv hc hg,torsion_scalar,pow_add]
    ring
  have hb (w : Vec) : beta F (c • v) (c • w) = c^(d+2) * beta F v w := by
    rw [beta_hom,ContinuousLinearMap.smul_apply,smul_eq_mul,beta_smul,pow_succ _ (d+1),mul_assoc]
  have he := congrArg Complex.ofReal (pot_exp_scale d g hv hc)
  rw [Complex.ofReal_mul,Complex.ofReal_pow] at he
  have hz : c^(d+2) * conj (c^(d+2)) = (↑(‖c‖^2) : ℂ)^(d+2) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,← Complex.ofReal_pow]
    congr 1
    ring
  change psiTerm F L _ _ _ _ = psiTerm F L _ _ _ _
  change _ * (Real.exp (2 * L (c • v)) : ℂ) = (Real.exp (2 * L v) : ℂ) at he
  simp only [psiTerm,alt,hb,ht,← he,← hz,map_mul]
  ring

private theorem equiv_sub {a b : One Vec} (ha : Equivariant K a) (hb : Equivariant K b) :
    Equivariant K (a-b) := by
  intro y hy hx z hz w
  simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply,ha y hy hx z hz,hb y hy hx z hz]

private theorem model_potential (k : ℝ) : potential k (fun _ => 0) = model k := by
  funext y
  simp [potential]

theorem reference_equivariant (h : Presents F B) (A : BoxPartition B K j χ) :
    Equivariant ∅ (referenceB h j χ) := by
  apply equiv_sub _ (shift_basic h A).2.1
  rw [canonical,← model_potential]
  exact fun _ hv _ _ hc => (pot_scale _ hv hc contMDiffAt_const).1

theorem reference_scale (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (hc : c ≠ 0) (p q : Vec) :
    dOne (referenceB h j χ) (c • v) (c • p) (c • q) = dOne (referenceB h j χ) v p q :=
  dOne_smul isClosed_empty (reference_equivariant h A) (reference_smooth h A)
    hv (by simp) hc p q

theorem totalXi_scale (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) {c : ℂ} (hc : c ≠ 0) (p q r : Vec) :
    totalXi h K j χ u (c • v) (c • p) (c • q) (c • r) = totalXi h K j χ u v p q r := by
  let L := potential (twist d) (correctedLog h K j χ u)
  let S := dc L - liftedEta h K j χ u
  have hL : SmoothOff K (dc L) :=
    fun _ hy hx' => dc_smooth (pot_reg _ hy (correctedLog_smooth h hk A hu hx'))
  have hE : Equivariant K (dc L) :=
    fun _ hy hx' _ hz => (pot_scale _ hy hz (correctedLog_smooth h hk A hu hx')).1
  have ha : Equivariant K (liftedEta h K j χ u) := combine_equivariant h A _
  have hS : Equivariant K S := equiv_sub hE ha
  have hSm : SmoothOff K S := fun y hy hx' =>
    (hL y hy hx').sub (lifted_smooth h hk A hu y hy hx')
  have hb : Equivariant K (referenceB h j χ) :=
    fun y hy _ => reference_equivariant h A y hy (by simp)
  have hg := correctedLog_smooth h hk A hu hx
  have hdL := dOne_smul hk.compact.isClosed hE hL hv hx hc
  have hdS := dOne_smul hk.compact.isClosed hS hSm hv hx hc
  have he := (equiv_sub hS hb) v hv hx c hc
  dsimp only [S,L] at hdL hdS he
  simp only [totalXi,xi,cs,alt,ha v hv hx c hc,he,hdL,hdS,
    reference_scale h A hv hc,psi_scale F hv hc hg]


theorem reference_value_radial (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (c : ℂ) : referenceB h j χ v (c • v) = -(twist d : ℂ) * c := by
  rw [referenceB,Pi.sub_apply,ContinuousLinearMap.sub_apply,(shift_basic h A).2.2 v hv c,
    sub_zero,canonical,← model_potential,potential_radial _ hv contMDiffAt_const]

theorem reference_radial (h : Presents F B) (A : BoxPartition B K j χ)
    (hv : v ≠ 0) (c : ℂ) (w : Vec) : dOne (referenceB h j χ) v (c • v) w = 0 := by
  apply dOne_radial isClosed_empty (reference_equivariant h A) (reference_smooth h A)
    _ hv (by simp)
  intro y hy _ z
  rw [reference_value_radial h A hy,reference_value_radial h A hv]

theorem totalXi_radial (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) (c : ℂ) (q r : Vec) :
    totalXi h K j χ u v (c • v) q r = 0 := by
  let L := potential (twist d) (correctedLog h K j χ u)
  let S := dc L - liftedEta h K j χ u
  have hL : SmoothOff K (dc L) :=
    fun _ hy hx' => dc_smooth (pot_reg _ hy (correctedLog_smooth h hk A hu hx'))
  have hE : Equivariant K (dc L) :=
    fun _ hy hx' _ hz => (pot_scale _ hy hz (correctedLog_smooth h hk A hu hx')).1
  have ha : Equivariant K (liftedEta h K j χ u) := combine_equivariant h A _
  have hS : Equivariant K S := equiv_sub hE ha
  have hSm : SmoothOff K S := fun y hy hx' =>
    (hL y hy hx').sub (lifted_smooth h hk A hu y hy hx')
  have hrad (y : Vec) (hy : y ≠ 0) (hy' : point y ∈ Kᶜ) (z : ℂ) :
      dc L y (z • y) = -(twist d : ℂ) * z :=
    potential_radial _ hy (correctedLog_smooth h hk A hu hy') z
  have hη (y : Vec) (hy : y ≠ 0) (z : ℂ) : liftedEta h K j χ u y (z • y) = 0 :=
    combine_radial h A _ hy z
  have hrS (y : Vec) (hy : y ≠ 0) (hy' : point y ∈ Kᶜ) (z : ℂ) :
      S y (z • y) = -(twist d : ℂ) * z := by
    rw [show S y (z • y) = dc L y (z • y) - liftedEta h K j χ u y (z • y) from rfl,
      hη y hy,sub_zero,hrad y hy hy']
  have hdL := dOne_radial hk.compact.isClosed hE hL
    (fun y hy hy' z => (hrad y hy hy' z).trans (hrad v hv hx z).symm) hv hx c
  have hdS := dOne_radial hk.compact.isClosed hS hSm
    (fun y hy hy' z => (hrS y hy hy' z).trans (hrS v hv hx z).symm) hv hx c
  have he : (S - referenceB h j χ) v (c • v) = 0 := by
    rw [Pi.sub_apply,ContinuousLinearMap.sub_apply,hrS v hv hx,reference_value_radial h A hv,sub_self]
  dsimp only [S,L] at hdL hdS he
  simp only [totalXi,xi,cs,alt,psiTerm,hη v hv c,he,hdL,hdS,reference_radial h A hv,
    torsion_radial F hv (correctedLog_smooth h hk A hu hx),beta_radial,map_zero,
    mul_zero,zero_mul,zero_add,sub_zero,neg_zero]

end Levi.CP2.Bundle
