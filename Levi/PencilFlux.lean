import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes' formula on the regular squares of the pencil base

The outward flux of (Re B, −Im B) is the imaginary part of the
counterclockwise boundary integral of B dz. Its divergence equals
twice the real part of the Wirtinger derivative with respect to z̄.
-/

noncomputable section
namespace Levi.ConePencil
open MeasureTheory Set

/-- Outward flux in the affine base chart, with the right and top sides first. -/
def flux (B : ℂ → ℂ) (x y h : ℝ) : ℝ :=
  ((∫ t in y..(y+h), (B ⟨x+h,t⟩).re) - (∫ t in y..(y+h), (B ⟨x,t⟩).re)) -
  ((∫ t in x..(x+h), (B ⟨t,y+h⟩).im) - (∫ t in x..(x+h), (B ⟨t,y⟩).im))

/-- Membership in the closed square of side h with lower left corner (x,y). -/
def inSquare (x y h : ℝ) (z : ℂ) : Prop :=
  z.re ∈ Set.Icc x (x+h) ∧ z.im ∈ Set.Icc y (y+h)

/-- Stokes' formula in the affine chart. In particular, changing from the
coefficient of the one-form to the real flux contributes a factor of two. -/
theorem flux_eq_integral {B : ℂ → ℂ} {x y h : ℝ} (hh : 0 < h)
    (hs : ∀ z, inSquare x y h z → ContDiffAt ℝ 1 B z) :
    flux B x y h =
      ∫ p in Icc (x,y) (x+h,y+h),
        (fderiv ℝ B ⟨p.1,p.2⟩ 1 + Complex.I * fderiv ℝ B ⟨p.1,p.2⟩ Complex.I).re := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  let f := Complex.reCLM ∘ B ∘ e
  let g := fun p => -Complex.imCLM (B (e p))
  let a : ℝ × ℝ := (x,y)
  let b : ℝ × ℝ := (x+h,y+h)
  have hab : a ≤ b := ⟨le_add_of_nonneg_right hh.le, le_add_of_nonneg_right hh.le⟩
  have reg (p : ℝ × ℝ) (hp : p ∈ Icc a b) : ContDiffAt ℝ 1 B (e p) :=
    hs (e p) ⟨⟨hp.1.1,hp.2.1⟩,⟨hp.1.2,hp.2.2⟩⟩
  have hf (p : ℝ × ℝ) (hp : p ∈ Icc a b) : ContDiffAt ℝ 1 f p :=
    Complex.reCLM.contDiff.contDiffAt.comp p ((reg p hp).comp p e.contDiff.contDiffAt)
  have hg (p : ℝ × ℝ) (hp : p ∈ Icc a b) : ContDiffAt ℝ 1 g p :=
    (Complex.imCLM.contDiff.contDiffAt.comp p ((reg p hp).comp p e.contDiff.contDiffAt)).neg
  have hi : IntegrableOn (fun p => fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hf' := (hf p hp).fderiv_right (m := 0) (by simp)
    have hg' := (hg p hp).fderiv_right (m := 0) (by simp)
    exact ((hf'.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).add
      (hg'.clm_apply (contDiffAt_const (c := ((0,1) : ℝ × ℝ))))).continuousAt
  have sub : (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) \ (∅ : Set (ℝ × ℝ)) ⊆ Icc a b := by
    rw [Icc_prod_eq]
    exact diff_subset.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have H := integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le
    f g (fderiv ℝ f) (fderiv ℝ g) a b hab ∅ countable_empty
    (fun p hp => (hf p hp).continuousAt.continuousWithinAt)
    (fun p hp => (hg p hp).continuousAt.continuousWithinAt)
    (fun p hp => ((hf p (sub hp)).differentiableAt le_rfl).hasFDerivAt)
    (fun p hp => ((hg p (sub hp)).differentiableAt le_rfl).hasFDerivAt) hi
  calc
    flux B x y h = ∫ p in Icc a b, fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1) := by
      rw [H]
      simp only [g,intervalIntegral.integral_neg,sub_neg_eq_add]
      change _ = ((-(∫ t in x..(x+h), (B ⟨t,y+h⟩).im) + (∫ t in x..(x+h), (B ⟨t,y⟩).im)) +
        (∫ t in y..(y+h), (B ⟨x+h,t⟩).re)) - (∫ t in y..(y+h), (B ⟨x,t⟩).re)
      unfold flux
      abel
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      have hd := ((reg p hp).differentiableAt le_rfl).hasFDerivAt.comp p e.hasFDerivAt
      have df := (Complex.reCLM.hasFDerivAt.comp p hd).fderiv
      have dg := ((Complex.imCLM.hasFDerivAt.comp p hd).neg).fderiv
      dsimp only [f,g] at ⊢
      dsimp only [Function.comp_apply] at dg
      rw [df,dg,Complex.add_re,Complex.I_mul_re]
      rfl

/-- Positivity on a closed square disjoint from the exceptional set. -/
theorem flux_nonneg {B : ℂ → ℂ} {x y h : ℝ} (hh : 0 < h)
    (hs : ∀ z, inSquare x y h z → ContDiffAt ℝ 1 B z ∧
      0 ≤ (fderiv ℝ B z 1 + Complex.I * fderiv ℝ B z Complex.I).re) :
    0 ≤ flux B x y h := by
  rw [flux_eq_integral hh (fun z hz => (hs z hz).1)]
  apply setIntegral_nonneg measurableSet_Icc
  intro p hp
  exact (hs ⟨p.1,p.2⟩ ⟨⟨hp.1.1,hp.2.1⟩,⟨hp.1.2,hp.2.2⟩⟩).2

private theorem re_vertical {B : ℂ → ℂ} (hc : Continuous B) (x : ℝ) :
    Continuous (fun t : ℝ => (B ⟨x,t⟩).re) :=
  Complex.continuous_re.comp (hc.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id)))

private theorem im_horizontal {B : ℂ → ℂ} (hc : Continuous B) (y : ℝ) :
    Continuous (fun t : ℝ => (B ⟨t,y⟩).im) :=
  Complex.continuous_im.comp (hc.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk continuous_const)))

private def opposite (f : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ :=
  (∫ t in y..(y+h), f (x+h) t) - (∫ t in y..(y+h), f x t)

private theorem edge_sum {f : ℝ → ℝ} (hf : Continuous f) (y h : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∫ t in (y+j*h)..(y+j*h+h), f t) = ∫ t in y..(y+n*h), f t := by
  simpa only [Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero,add_mul,one_mul,← add_assoc] using
    intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun j : ℕ => y+j*h) (n := n) (fun _ _ => hf.intervalIntegrable _ _)

private theorem opposite_grid {f : ℝ → ℝ → ℝ} (hf : ∀ a, Continuous (f a))
    (x y h : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, opposite f (x+i*h) (y+j*h) h) =
      opposite f x y (n*h) := by
  have telescope (a : ℝ) :
      (∑ i ∈ Finset.range n, opposite f (x+i*h) a h) =
        (∫ t in a..(a+h), f (x+n*h) t) - (∫ t in a..(a+h), f x t) := by
    simpa only [opposite,Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero,add_mul,one_mul,
      ← add_assoc] using
      Finset.sum_range_sub (fun i : ℕ => ∫ t in a..(a+h), f (x+i*h) t) n
  simp_rw [telescope]
  rw [Finset.sum_sub_distrib,edge_sum (hf _),edge_sum (hf _)]
  rfl

/-- Exact cancellation of all interior edges on a uniform grid.
No differentiability is required along the subdivision lines. -/
theorem flux_grid {B : ℂ → ℂ} (hc : Continuous B) (x y h : ℝ) (n : ℕ) :
    flux B x y (n*h) = ∑ p ∈ Finset.range n ×ˢ Finset.range n,
      flux B (x + (p.1:ℝ)*h) (y + (p.2:ℝ)*h) h := by
  let f (x t : ℝ) := (B ⟨x,t⟩).re
  let g (y t : ℝ) := (B ⟨t,y⟩).im
  have split (u v r : ℝ) : flux B u v r = opposite f u v r - opposite g v u r := rfl
  rw [Finset.sum_product]
  simp_rw [split,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j : ℕ => opposite f (x+i*h) (y+j*h) h),
    opposite_grid (f := f) (re_vertical hc),opposite_grid (f := g) (im_horizontal hc)]

private theorem opposite_bound {f : ℝ → ℝ → ℝ} (hf : ∀ a, Continuous (f a))
    {x y h ε : ℝ} (hh : 0 < h)
    (ho : ∀ t ∈ Icc y (y+h), |f (x+h) t - f x t| ≤ ε) :
    |opposite f x y h| ≤ h * ε := by
  unfold opposite
  rw [← intervalIntegral.integral_sub ((hf _).intervalIntegrable _ _)
    ((hf _).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have bound : ∀ t ∈ uIoc y (y+h), ‖f (x+h) t - f x t‖ ≤ ε := by
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)]
    intro t ht
    simpa only [Real.norm_eq_abs] using ho t (Ioc_subset_Icc_self ht)
  simpa only [add_sub_cancel_left,abs_of_pos hh,mul_comm ε] using
    intervalIntegral.norm_integral_le_of_norm_le_const bound

/-- The cost of a square meeting the exceptional locus is bounded by its
side length times twice the oscillation of the coefficient. -/
theorem flux_lower {B : ℂ → ℂ} (hc : Continuous B) {x y h ε : ℝ} (hh : 0 < h)
    (ho : ∀ z w, inSquare x y h z → inSquare x y h w → dist (B z) (B w) ≤ ε) :
    -(2*h*ε) ≤ flux B x y h := by
  have hx : x ≤ x+h := le_add_of_nonneg_right hh.le
  have hy : y ≤ y+h := le_add_of_nonneg_right hh.le
  have hv := opposite_bound (f := fun x t => (B ⟨x,t⟩).re) (re_vertical hc)
    (x := x) (y := y) (ε := ε) hh (by
      intro t ht
      have d := ho ⟨x+h,t⟩ ⟨x,t⟩ ⟨right_mem_Icc.mpr hx,ht⟩ ⟨left_mem_Icc.mpr hx,ht⟩
      rw [dist_eq_norm] at d
      exact (Complex.abs_re_le_norm _).trans d)
  have hw := opposite_bound (f := fun y t => (B ⟨t,y⟩).im) (im_horizontal hc)
    (x := y) (y := x) (ε := ε) hh (by
      intro t ht
      have d := ho ⟨t,y+h⟩ ⟨t,y⟩ ⟨ht,right_mem_Icc.mpr hy⟩ ⟨ht,left_mem_Icc.mpr hy⟩
      rw [dist_eq_norm] at d
      exact (Complex.abs_im_le_norm _).trans d)
  change -(2*h*ε) ≤ opposite (fun x t => (B ⟨x,t⟩).re) x y h -
    opposite (fun y t => (B ⟨t,y⟩).im) y x h
  linarith only [(abs_le.mp hv).1, (abs_le.mp hw).2]

end Levi.ConePencil
