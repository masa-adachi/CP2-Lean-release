import Levi.BundleAlt
import Levi.BundleEstimate
import Levi.BundleXiBasic
import Levi.FlatCalculus

/-!
# Integrability of the weighted primitive (Lemma 6.1)

We use the tensor norm of a horizontal three-form on the unit sphere.
The sum is over ordered triples of the six real Cartesian directions,
so its square includes the usual multiplicity of six for alternating
three-forms. Each complex rescaling rotates three real coordinate planes
and multiplies every length by the same factor. The cube of the weight
compensates for all three arguments of the form.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement ConeMetric
open scoped ContDiff

def xiComponentSum (T : Vec → Vec → Vec → ℂ) (f g h : Ax → Vec) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖T (f i) (g j) (h k)‖ ^ 2

def xiSizeAt (X : Vec → Vec → Vec → Vec → ℂ) (v : Vec) :=
  Real.sqrt (weight v ^ 3 * xiComponentSum (X v) unitA unitA unitA)

def xiSize (X : Vec → Vec → Vec → Vec → ℂ) (x : P) := xiSizeAt X (liftP x)

private theorem axis_rotation (f : Vec → ℂ)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsm : ∀ (r : ℝ) a, f (r • a) = (r:ℂ) * f a) (c : ℂ) :
    ∑ i : Ax, ‖f (c • unitA i)‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : Ax, ‖f (unitA i)‖ ^ 2 := by
  have pair (u : Vec) : ‖f (c • u)‖ ^ 2 + ‖f (c • Complex.I • u)‖ ^ 2 =
      ‖c‖ ^ 2 * (‖f u‖ ^ 2 + ‖f (Complex.I • u)‖ ^ 2) := by
    have expand (t : ℂ) : t • u = t.re • u + t.im • (Complex.I • u) := by
      simpa only [add_smul,mul_smul,Complex.coe_smul] using
        congrArg (fun z : ℂ => z • u) (Complex.re_add_im t).symm
    rw [← mul_smul,expand c,expand (c*Complex.I),Complex.mul_I_re,Complex.mul_I_im]
    simp only [hadd,hsm,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : unitA (.inr i) = Complex.I • unitA (.inl i) := by
    funext j
    simp [unitA,Pi.single_apply]
  rw [hi]
  exact pair _

private theorem component_scale (T : Vec → Vec → Vec → ℂ) (ht : TriAlt T) (c : ℂ) :
    let C := fun i => c • unitA i
    xiComponentSum T C C C = (‖c‖ ^ 2) ^ 3 * xiComponentSum T unitA unitA unitA := by
  let C := fun i => c • unitA i
  have cycle (a b d : Vec) : T a b d = T d a b := by
    rw [ht.swap23,ht.swap12 a d,neg_neg]
  have cyc (f g h : Ax → Vec) : xiComponentSum T f g h = xiComponentSum T h f g := by
    unfold xiComponentSum
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => by rw [cycle]
  have rot (f g : Ax → Vec) :
      xiComponentSum T f g C = ‖c‖ ^ 2 * xiComponentSum T f g unitA := by
    rw [xiComponentSum,xiComponentSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cycle (f i) (g j)]
    exact axis_rotation (fun a => T a (f i) (g j)) (fun _ _ => ht.add _ _ _ _)
      (fun _ _ => ht.smul _ _ _ _) c
  change xiComponentSum T C C C = _
  rw [rot,cyc C C unitA,rot,cyc unitA C unitA,rot]
  ring

theorem xiSizeAt_scale {X : Vec → Vec → Vec → Vec → ℂ} {v : Vec} {c : ℂ}
    (ht : TriAlt (X (c • v))) (he : ∀ p q r, X (c • v) (c • p) (c • q) (c • r) = X v p q r) :
    xiSizeAt X (c • v) = xiSizeAt X v := by
  have hs := component_scale _ ht c
  simp only [xiComponentSum,he] at hs
  unfold xiSizeAt xiComponentSum
  rw [weight_smul,mul_pow,hs]
  congr 1
  ring

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ} {u : P → ℝ} {v : Vec}

theorem xiSize_eq (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) (hv : v ≠ 0) (hx : point v ∈ Kᶜ) :
    xiSize (totalXi h K j χ u) (point v) = xiSizeAt (totalXi h K j χ u) v := by
  obtain ⟨c,hc,he⟩ := liftP_smul hv
  rw [xiSize,he]
  exact xiSizeAt_scale (triAlt_xi _ _ _ _ _) (totalXi_scale h hk A hu hv hx hc)

theorem xiSize_continuousOn (h : Presents F B) (hk : B.atlas.Witness K)
    (A : BoxPartition B K j χ) (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ContinuousOn (xiSize (totalXi h K j χ u)) Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply descend_cont
  intro y hy he
  subst x
  let X := totalXi h K j χ u
  have hsum (f : Ax → Vec → ℝ) (hf : ∀ i, ContinuousAt (f i) y) :
      ContinuousAt (fun t => ∑ i, f i t) y :=
    tendsto_finset_sum (f := f) (a := fun i => f i y) _ (fun i _ => hf i)
  have hX (i l k : Ax) : ContinuousAt (fun t => ‖X t (unitA i) (unitA l) (unitA k)‖ ^ 2) y :=
    (totalXi_smooth h hk A hu hy hx _ _ _).continuousAt.norm.pow 2
  have hc : ContinuousAt (xiSizeAt X) y := by
    unfold xiSizeAt xiComponentSum
    exact (((weight_smooth y).continuousAt.pow 3).mul
      (hsum (fun i t => ∑ l, ∑ k, ‖X t (unitA i) (unitA l) (unitA k)‖ ^ 2)
        (fun i => hsum (fun l t => ∑ k, ‖X t (unitA i) (unitA l) (unitA k)‖ ^ 2)
          (fun l => hsum _ (hX i l))))).sqrt
  apply hc.congr
  filter_upwards [isOpen_ne.mem_nhds hy,(continuousAt_point hy).eventually
    (hk.compact.isClosed.isOpen_compl.eventually_mem hx)] with t ht ht'
  exact (xiSize_eq h hk A hu ht ht').symm

private theorem unit_rep (x : P) : ∃ y : Vec, y ≠ 0 ∧ point y = x ∧ weight y = 1 := by
  let c := (↑(Real.sqrt (weight (liftP x))) : ℂ)⁻¹
  have hw := weight_pos (liftP_ne x)
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne')
  refine ⟨c • liftP x,smul_ne_zero hc (liftP_ne x),
    (point_scale (liftP_ne x) hc).trans (point_liftP x),?_⟩
  rw [weight_smul]
  unfold c
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt hw.le,inv_mul_cancel₀ hw.ne']

private theorem xiSize_bound {X : Vec → Vec → Vec → Vec → ℂ} {m b : ℝ}
    (hw : weight v = 1) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (he : ∀ p q r : Vec, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖r‖ ≤ 1 →
      m * ‖X v p q r‖ ≤ 100000 * b) :
    m * xiSizeAt X v ≤ 1500000 * b := by
  have hn (i : Ax) : ‖unitA i‖ ≤ 1 := by
    rcases i with i | i <;> simp [unitA,Pi.norm_single]
  have hd (i l k : Ax) :
      m ^ 2 * ‖X v (unitA i) (unitA l) (unitA k)‖ ^ 2 ≤ (100000 * b) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (he _ _ _ (hn i) (hn l) (hn k)) 2
  rw [xiSizeAt,hw,one_pow,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  have hpos : 0 ≤ xiComponentSum (X v) unitA unitA unitA := by
    unfold xiComponentSum
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow,Real.sq_sqrt hpos,xiComponentSum]
  simp only [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ =>
    Finset.sum_le_sum (fun k _ => hd i l k)))).trans
  simp [Ax,Finset.sum_const,nsmul_eq_mul]
  nlinarith only [sq_nonneg b]

theorem xiSize_near (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    ∀ᶠ x in 𝓝ˢ K ⊓ 𝓟 Kᶜ,
      (initial h hk A).rootWeight x * xiSize (totalXi h K j χ u) x ≤
        1500000 * liftCost h hk A u x := by
  filter_upwards [xi_near h hk A hu, show ∀ᶠ y in 𝓝ˢ K ⊓ 𝓟 Kᶜ, y ∈ Kᶜ from
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hy => hy)] with x he hx
  obtain ⟨y,hy,rfl,hw⟩ := unit_rep x
  rw [xiSize_eq h hk A hu hy hx]
  exact xiSize_bound hw (Real.sqrt_nonneg _) (liftCost_nn h hk A u hx) (he y hy rfl hw.ge)

/-- The first assertion of Lemma 6.1, in the ordered tensor norm. -/
theorem xi_integrable (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (initial h hk A) lap ConeMetric.grad u) :
    IntegrableOn (fun x => (initial h hk A).rootWeight x * xiSize (totalXi h K j χ u) x) Kᶜ fs := by
  have hc := hk.compact.isClosed
  have hs : ContinuousOn (fun x => (initial h hk A).rootWeight x *
      xiSize (totalXi h K j χ u) x) Kᶜ :=
    ((continuousOn_const.add (initial h hk A).continuous).sqrt).mul (xiSize_continuousOn h hk A hu)
  obtain ⟨U,ho,hku,hU⟩ := eventually_nhdsSet_iff_exists.mp
    (eventually_inf_principal.mp (xiSize_near h hk A hu))
  have hk' : Uᶜ ⊆ Kᶜ := compl_subset_compl.mpr hku
  obtain ⟨M,hM⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn (hs.mono hk')
  have hi := (integrable_const |M|).add ((liftCost_integrable h hk A hu).const_mul 1500000)
  refine hi.mono' (hs.aestronglyMeasurable hc.measurableSet.compl) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet.compl] with y hy
  by_cases hn : y ∈ U
  · have hy0 : 0 ≤ (initial h hk A).rootWeight y * xiSize (totalXi h K j χ u) y :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hy0]
    exact (hU y hn hy).trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact (hM y hn).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (liftCost_nn h hk A u hy))))

end Levi.CP2.Bundle
