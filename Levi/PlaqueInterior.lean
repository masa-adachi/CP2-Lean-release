import Levi.PlaqueLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Interior form of Proposition 5.2

Uniform bounds for the coefficients and their derivatives along v suffice
for the difference estimates. Hessian symmetry identifies the output on
the smaller box with the derivative of the scalar directional derivative.
-/
noncomputable section
namespace Levi.Transverse.Plaque
open Filter Function MeasureTheory Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T S U : Set X} {A : X → Bilinear (Cot X)} {b ρ q χ : X → ℝ}
    {k C M h : ℝ} {v x : X}

private theorem step_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : X → F} (ho : IsOpen T) (hf : ContDiffOn ℝ 1 f T)
    (hc : 0 ≤ C) (hb : ∀ y ∈ T, ‖fderiv ℝ f y v‖ ≤ C)
    (hh : h ≠ 0) (hx : ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T) :
    ‖h⁻¹ • (f (x + h • v) - f x)‖ ≤ C := by
  apply (sq_le_sq₀ (norm_nonneg _) hc).mp
  apply (segment_estimate ho hf hh hx).trans
  have hi : ContinuousOn (fun t : ℝ => ‖fderiv ℝ f (x + t • (h • v)) v‖^2) (Icc 0 1) :=
    (((hf.continuousOn_fderiv_of_isOpen ho le_rfl).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hx).clm_apply
      continuousOn_const).norm.pow 2
  have hle := setIntegral_mono_on (μ := volume) (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((continuousOn_const (c := C^2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb _ (hx t (Ioc_subset_Icc_self ht))) 2)
  simpa [setIntegral_const,Real.volume_real_Ioc] using hle

private theorem apply_bound {B : Bilinear (Cot X)} (hb : ‖B‖ ≤ C) (u l : Cot X) :
    |B u l| ≤ C * ‖u‖ * ‖l‖ := by
  rw [← Real.norm_eq_abs]
  exact ((B u).le_opNorm l).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))

structure Fields (T : Set X) (A : X → Bilinear (Cot X)) (b : X → ℝ)
    (v : X) (k C : ℝ) : Prop where
  pos : 0 < k
  nonneg : 0 ≤ C
  elliptic : ∀ y ∈ T, ∀ u, k * ‖u‖^2 ≤ A y u u
  lower : ∀ y ∈ T, k ≤ b y
  bound : ∀ y ∈ T, ‖A y‖ ≤ C
  smoothA : ContDiffOn ℝ 1 A T
  smoothb : ContDiffOn ℝ 1 b T
  dA : ∀ y ∈ T, ‖fderiv ℝ A y v‖ ≤ C
  db : ∀ y ∈ T, ‖fderiv ℝ b y v‖ ≤ C

theorem Fields.coeff (a : Fields T A b v k C) (ho : IsOpen T) (M : ℝ)
    (hh : h ≠ 0) (hx : ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T) :
    Coeff (A x) (A (x+h • v)) (b x) (b (x+h • v)) (min k (k*(2*kappa M)))
      (max C (C*(2*Real.exp (2*M)))) M h := by
  have hy : x+h • v ∈ T := by simpa using hx 1 (right_mem_Icc.mpr zero_le_one)
  have hp := mul_pos zero_lt_two (kappa_pos M)
  refine ⟨fun u => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (a.elliptic _ hy u), apply_bound ((a.bound _ hy).trans (le_max_left _ _)), ?_,
    a.pos.le.trans (a.lower _ hy),
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (a.lower _ hy) hp.le), ?_⟩
  · intro u l
    have hle := apply_bound ((step_bound ho a.smoothA a.nonneg a.dA hh hx).trans
      (le_max_left C (C*(2*Real.exp (2*M))))) u l
    simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,
      div_eq_inv_mul] using hle
  · have hle := step_bound ho a.smoothb a.nonneg a.db hh hx
    rw [smul_eq_mul, Real.norm_eq_abs, ← div_eq_inv_mul] at hle
    exact (mul_le_mul_of_nonneg_right hle (mul_pos zero_lt_two (Real.exp_pos _)).le).trans
      (le_max_right _ _)

theorem derivative_direction (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (v : X) (hx : x ∈ T) :
    fderiv ℝ (fun y => fderiv ℝ q y v) x = fderiv ℝ (fderiv ℝ q) x v := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ q) T := hq.fderiv_of_isOpen ho (by norm_num)
  have hd := (hD.differentiableOn le_rfl).differentiableAt (ho.mem_nhds hx)
  have hsym := (hq.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  ext y
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hsym y v

private theorem steps {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[≠] 0) ∧ ∀ n, r n ≠ 0 ∧ |r n| < δ := by
  obtain ⟨s,h⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0:ℝ))
  have ha : ∀ᶠ n in atTop, s n ≠ 0 ∧ |s n| < δ := by
    have h₁ : Tendsto (fun n => |s n|) atTop (𝓝 0) := by
      simpa using (h.mono_right nhdsWithin_le_nhds).abs
    exact (h.eventually self_mem_nhdsWithin).and (h₁.eventually (gt_mem_nhds hδ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  exact ⟨fun n => s (n+N), h.comp (tendsto_add_atTop_nat N), fun n => hN _ (Nat.le_add_left N n)⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddRightInvariant] [SFinite μ]

/-- (5.3) on a smaller set U where χ is one. The support conditions apply
only to χθₙ, so the closure of U is allowed to meet the deleted set. -/
theorem Weak.interior {D δ : ℝ} (w : Weak μ T A b ρ q) (a : Fields T A b v k C)
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (hδ : 0 < δ) (box : ∀ h : ℝ, |h| < δ → ∀ x ∈ S, x+h • v ∈ T ∧ ρ (x+h • v) = ρ x)
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x ∈ S, speed χ x ≤ D) (hρ : ContinuousOn ρ T)
    (hgrad : IntegrableOn (fun x => ‖fderiv ℝ q x‖ ^ 2) T μ)
    (hpot : IntegrableOn (fun x => ‖ρ x • q x‖ ^ 2) T μ) (hM : ∀ x ∈ T, |q x| ≤ M)
    (H : Cutoffs μ S χ ρ) (hm : MeasurableSet U) (hu : U ⊆ S) (h1 : ∀ x ∈ U, χ x = 1) :
    IntegrableOn (fun x => ‖fderiv ℝ (fun y => fderiv ℝ q y v) x‖^2) U μ ∧
    IntegrableOn (fun x => ‖ρ x • fderiv ℝ q x v‖^2) U μ := by
  obtain ⟨r,hr0,hr⟩ := steps hδ
  have ht : S ⊆ T := fun x hx => by simpa using (box 0 (by simpa) x hx).1
  have seg (n : ℕ) (x : X) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      x + t • (r n • v) ∈ T := by
    rw [smul_smul]
    apply (box (t*r n) _ x hx).1
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hr n).2
  have h := w.plaque_energy hs ho hq (fun n => (hr n).1) hr0 seg hχ hχb hdχ hρ
    (fun n x hx => (box _ (hr n).2 x hx).2) hgrad hpot
    (lt_min a.pos (mul_pos a.pos (mul_pos zero_lt_two (kappa_pos M))))
    (a.nonneg.trans (le_max_left C (C*(2*Real.exp (2*M))))) hM
    (fun n x hx => a.coeff ho M (hr n).1 (seg n x hx)) H
  have hD : ContDiffOn ℝ 1 (fderiv ℝ q) T := hq.fderiv_of_isOpen ho (by norm_num)
  have hDD := ((hD.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
    (continuousOn_const (c := v))).norm.pow 2
  have hQ := (hρ.smul (hD.continuousOn.clm_apply (continuousOn_const (c := v)))).norm.pow 2
  have hs₁ : IntegrableOn (fun x => ‖fderiv ℝ (fderiv ℝ q) x v‖^2) U μ := by
    refine (h.mono_set hu).mono' ((hDD.aestronglyMeasurable ho.measurableSet).mono_set
      (hu.trans ht)) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),h1 x hx,one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  constructor
  · apply hs₁.congr
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [derivative_direction ho hq v (ht (hu hx))]
  · refine (h.mono_set hu).mono' ((hQ.aestronglyMeasurable ho.measurableSet).mono_set
      (hu.trans ht)) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),h1 x hx,one_mul,one_mul]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Levi.Transverse.Plaque
