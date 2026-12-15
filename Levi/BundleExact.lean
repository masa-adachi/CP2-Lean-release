import Levi.BundleTransgression
import Levi.BundlePsi
import Levi.BundleAlt
import Levi.BundleXiBasic
import Levi.BundleAffineD
import Levi.BundleNear

/-!
# The density identity in an affine chart

The horizontal four-form of the corrected metric contracts to its
projective density. The other square in the transgression is the
reference density, already given by the gluing identity.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped Manifold ContDiff ComplexConjugate

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {v : Vec}

/-- Differentiating the evaluation of an alternating form preserves the
alternation of the three argument slots. -/
private theorem triAlt_deriv {X : Vec → Vec → Vec → Vec → ℂ}
    (h : ∀ y, TriAlt (X y)) (hd : ∀ i j k, DifferentiableAt ℝ (fun y => X y i j k) v)
    (p : Vec) : TriAlt (fun i j k => fderiv ℝ (fun y => X y i j k) v p) := by
  constructor
  · intro a b c e
    simp only [(h _).add,fderiv_add (hd _ _ _) (hd _ _ _),ContinuousLinearMap.add_apply]
  · intro t a b c
    simp only [(h _).smul,fderiv_const_mul (hd _ _ _),ContinuousLinearMap.smul_apply,smul_eq_mul]
  · intro a b c
    simp only [(h _).swap12 a b c,fderiv_neg,ContinuousLinearMap.neg_apply]
  · intro a b c
    simp only [(h _).swap23 a b c,fderiv_neg,ContinuousLinearMap.neg_apply]

theorem topAlt_dThree {X : Vec → Vec → Vec → Vec → ℂ}
    (h : ∀ y, TriAlt (X y)) (hd : ∀ i j k, DifferentiableAt ℝ (fun y => X y i j k) v) :
    TopAlt (dThree X v) := by
  have ht := triAlt_deriv h hd
  constructor
  · intros
    simp only [dThree,map_add,(ht _).add]
    ring
  · intros
    simp only [dThree,map_smul,Complex.real_smul,(ht _).smul]
    ring
  · intro p q r s
    simp only [dThree,(ht _).swap12 p q]
    ring
  · intro p q r s
    simp only [dThree,(ht _).swap12 q r,(ht _).swap23 p q r]
    ring
  · intro p q r s
    simp only [dThree,(ht _).swap23 p r s,(ht _).swap23 q r s]
    ring

def densityForm (F : Form d) (L : Vec → ℝ) (v p q r s : Vec) : ℂ :=
  -wedge (dOne (dc L) v) (dOne (dc L) v) p q r s - dThree (psiTerm F L) v p q r s

theorem densityForm_alt (F : Form d) {L : Vec → ℝ} (hL : ContDiffAt ℝ ∞ L v) :
    TopAlt (densityForm F L v) := by
  have ht := topAlt_square (dc L) v
  have hp := topAlt_dThree (triAlt_psi F L) (fun p q r =>
    (psi_smooth F hL p q r).differentiableAt (by simp))
  constructor
  · intros
    simp only [densityForm,ht.add,hp.add]
    ring
  · intros
    simp only [densityForm,ht.smul,hp.smul]
    ring
  · intro p q r s
    simp only [densityForm,ht.swap12 p q,hp.swap12 p q]
    ring
  · intro p q r s
    simp only [densityForm,ht.swap23 p q r,hp.swap23 p q r]
    ring
  · intro p q r s
    simp only [densityForm,ht.swap34 p q r s,hp.swap34 p q r s]
    ring

theorem densityForm_contract (F : Form d) {L : Vec → ℝ} (hL : ContDiffAt ℝ ∞ L v) :
    contract v (densityForm F L v) = densityAt F L v := by
  have he (D : Two Vec) (p q : Vec) :
      -(wedge D D p (Complex.I • p) q (Complex.I • q)).re =
        planeSquare (fun a b => D a b) p q := by
    simp only [wedge,planeSquare,Complex.add_re,Complex.sub_re,Complex.mul_re]
    ring
  unfold contract densityAt
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [sample,densityForm,Complex.sub_re,Complex.neg_re,he,psi_derivative F hL]
  ring

theorem densityForm_radial (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (hv : v ≠ 0) (hx : point v ∈ Kᶜ) (c : ℂ) (p q r : Vec) :
    densityForm F (potential (twist d) (correctedLog h K j χ u)) v (c • v) p q r = 0 := by
  let L := potential (twist d) (correctedLog h K j χ u)
  have hL : SmoothOff K (dc L) := fun _ hy hx' => dc_smooth (pot_smooth h hk A hu hy hx')
  have hE : Equivariant K (dc L) :=
    fun _ hy hx' _ hz => (pot_scale _ hy hz (correctedLog_smooth h hk A hu hx')).1
  have hd : ∀ w, dOne (dc L) v (c • v) w = 0 := by
    apply dOne_radial hk.compact.isClosed hE hL _ hv hx c
    intro y hy hy' z
    rw [potential_radial _ hy (correctedLog_smooth h hk A hu hy'),
      potential_radial _ hv (correctedLog_smooth h hk A hu hx)]
  unfold L at hd
  simp only [densityForm,psi_exterior F (pot_smooth h hk A hu hv hx),wedge,quad,hd,
    torsion_radial F hv (correctedLog_smooth h hk A hu hx),beta_radial,map_zero,mul_zero,zero_mul,
    add_zero,sub_zero,neg_zero]

theorem densityForm_sample (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u)
    (m : Fin 3) (z : PlanePair) (hx : (chart m).symm z ∈ Kᶜ) :
    (sample (densityForm F (potential (twist d) (correctedLog h K j χ u)) (rep m z))
      (m+1) (m+2)).re = chartDensity z * density F (correctedLog h K j χ u) ((chart m).symm z) := by
  have hv := rep_ne m z
  have he : point (rep m z) = (chart m).symm z := point_eq hv
  have hy : point (rep m z) ∈ Kᶜ := by rwa [he]
  have hm : chart m (point (rep m z)) = z := by
    rw [he,(chart m).right_inv (show z ∈ (chart m).target by exact mem_univ _)]
  have hL := pot_smooth h hk A hu hv hy
  rw [← contract_chart hv _ (densityForm_alt F hL) (densityForm_radial h hk A hu hv hy)
    m (rep_self m z),densityForm_contract F hL,hm,← densityAt_eq F hv
      (correctedLog_smooth h hk A hu hy),he,mul_comm]

theorem reference_sample {a : One Vec} (ha : SmoothOff ∅ a) {g : P → ℝ}
    (hg : Glued a a g) (m : Fin 3) (z : PlanePair) :
    -(sample (wedge (dOne a (rep m z)) (dOne a (rep m z))) (m+1) (m+2)).re =
      chartDensity z * g ((chart m).symm z) := by
  have hp : ContDiffAt ℝ 2 (rep m) z := (rep_analytic m z).contDiffAt.restrict_scalars ℝ
  have hd := (ha _ (rep_ne m z) (by simp)).differentiableAt (by simp)
  rw [← hg m z]
  simp only [topPair,top,chartForm,sample,wedge,dOne_pull hp hd,rep_axis₁,rep_axis₂,one_smul]

/-- The pointwise exactness formula for the real top-degree densities. -/
theorem exact_chart (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) {g : P → ℝ}
    (hg : Glued (referenceB h j χ) (referenceB h j χ) g) (m : Fin 3) (z : PlanePair)
    (hx : (chart m).symm z ∈ Kᶜ) :
    (sample (dThree (totalXi h K j χ u) (rep m z)) (m+1) (m+2)).re =
      chartDensity z * (density F (correctedLog h K j χ u) ((chart m).symm z) -
        g ((chart m).symm z)) := by
  have hv := rep_ne m z
  have he : point (rep m z) = (chart m).symm z := point_eq hv
  have hy : point (rep m z) ∈ Kᶜ := by rwa [he]
  have hL := pot_smooth h hk A hu hv hy
  have ha := lifted_smooth h hk A hu _ hv hy
  have hb := reference_smooth h A _ hv (by simp)
  rw [mul_sub,← densityForm_sample h hk A hu m z hx,← reference_sample (reference_smooth h A) hg]
  simp only [sample,totalXi,dThree_xi F hL ha hb (psi_smooth F hL),densityForm,
    Complex.add_re,Complex.neg_re,Complex.sub_re]
  ring

end Levi.CP2.Bundle
