import Levi.PlaqueWeak

/-!
# Removing the transverse cutoff in (5.4)

The test χ² θ² w is compactly supported. The estimate for each fixed h
is integrated and θ is removed before any control uniform in h is used.
-/
noncomputable section
namespace Levi.Transverse.Plaque
open Filter Function MeasureTheory Set
open scoped Topology

section Passage
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Vanishing of errors bounded by the fixed-step energy times a scalar
tending to zero. This lemma permits an arbitrary number of components
and no assumption on the total measure. -/
theorem remove_cutoffs {g f : Y → ℝ} {θ W : ℕ → Y → ℝ} {ε : ℕ → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hm : ∀ n, AEStronglyMeasurable (θ n) ν)
    (hr : ∀ n, ∀ᵐ x ∂ν, θ n x ∈ Icc (0:ℝ) 1)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => θ n x) atTop (𝓝 1))
    (he : Tendsto ε atTop (𝓝 0))
    (hi : ∀ n, Integrable (W n) ν) (hz : ∀ n, (∫ x, W n x ∂ν) = 0)
    (h : ∀ n, ∀ᵐ x ∂ν, (θ n x)^2 * f x ≤ W n x + ε n * g x) :
    (∫ x, f x ∂ν) ≤ 0 := by
  let F := fun n x => (θ n x)^2 * f x
  have hf' (n : ℕ) : AEStronglyMeasurable (F n) ν :=
    ((hm n).pow 2).mul hf.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂ν, ‖F n x‖ ≤ ‖f x‖ := by
    filter_upwards [hr n] with x hx
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (θ n x))]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hx.1,hx.2])
  have lim : Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence _ hf' hf.norm hb ?_
    filter_upwards [ht] with x hx
    simpa only [one_pow,one_mul] using ((hx.pow 2).mul_const (f x))
  have lim' : Tendsto (fun n => ε n * ∫ x, g x ∂ν) atTop (𝓝 0) := by
    simpa using he.mul_const (∫ x, g x ∂ν)
  apply le_of_tendsto_of_tendsto lim lim'
  apply Eventually.of_forall
  intro n
  have hu := integral_mono_ae (hf.norm.mono' (hf' n) (hb n))
    ((hi n).add (hg.const_mul (ε n))) (h n)
  simp only [Pi.add_apply] at hu
  rwa [integral_add (hi n) (hg.const_mul (ε n)),hz n,zero_add,integral_const_mul] at hu

end Passage

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T S : Set X} {A : X → Bilinear (Cot X)} {b ρ q χ θ : X → ℝ}
    {k C M ε h : ℝ} {v x : X}

def expense (q : X → ℝ) (v : X) (χ ρ : X → ℝ) (C h : ℝ) (x : X) :=
  2*C * ((χ x * ‖plaqueDiff (fderiv ℝ q) v h x‖)^2 +
          (χ x * ‖plaqueDiff (fun y => ρ y • q y) v h x‖)^2 + ‖fderiv ℝ q x‖^2)

def cutoffTerm (A : X → Bilinear (Cot X)) (b ρ q χ θ : X → ℝ)
    (v : X) (h : ℝ) (x : X) :=
  let φ := test χ θ (plaqueDiff q v h)
  (shifted A b ρ q (h • v) φ x - shifted A b ρ q 0 φ x) / h

def speed (χ : X → ℝ) (x : X) := ‖fderiv ℝ χ x‖

theorem comparison (ha : Coeff (A x) (A (x+h • v)) (b x) (b (x+h • v)) k C M h)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hq : |q x| ≤ M) (hq' : |q (x+h • v)| ≤ M)
    (hd : DifferentiableAt ℝ q x) (hd' : DifferentiableAt ℝ q (x+h • v))
    (hs : χ x ∈ Icc (0:ℝ) 1) (ht : θ x ∈ Icc (0:ℝ) 1)
    (hχ : DifferentiableAt ℝ χ x) (hθ : DifferentiableAt ℝ θ x)
    (hρ : ρ (x+h • v) = ρ x) (hdt : ‖fderiv ℝ θ x‖ ≤ ε * |ρ x|) :
    (θ x)^2 * plaqueTest q v χ (speed χ) ρ k (2*C) h x ≤
      cutoffTerm A b ρ q χ θ v h x + ε * expense q v χ ρ C h x := by
  have hu := ha.test hc he hq hq' hs ht (fderiv ℝ q x) (fderiv ℝ q (x+h • v))
    (fderiv ℝ χ x) (fderiv ℝ θ x) hdt
  let w := plaqueDiff q v h x
  have hh : ‖plaqueDiff (fun y => ρ y • q y) v h x‖ = |ρ x*w| := by
    simp only [plaqueDiff,w,hρ,← smul_sub,smul_comm h⁻¹ (ρ x),Real.norm_eq_abs,
      smul_eq_mul]
    congr 1
    ring
  have heq : test χ θ (plaqueDiff q v h) x = (χ x)^2*(θ x)^2*w := by
    unfold test
    dsimp only [w]
    ring
  simp only [plaqueTest,speed,expense,hh,cutoffTerm,shifted,add_zero,hρ,
    test_differential hd hd' hχ hθ,heq]
  rw [show ε * (2*C*( _ + ‖fderiv ℝ q x‖^2)) =
    2*C*ε*((χ x*‖plaqueDiff (fderiv ℝ q) v h x‖)^2+(χ x*|ρ x*w|)^2+
     ‖fderiv ℝ q x‖^2) by ring]
  exact hu

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- Hypotheses on the transverse cutoffs. Smoothness of θ is unnecessary.
The product with χ has compact support in the punctured domain. -/
structure Cutoffs (μ : Measure X) (S : Set X) (χ ρ : X → ℝ) where
  θ : ℕ → X → ℝ
  ε : ℕ → ℝ
  lip : ∀ n, LocallyLipschitz (θ n)
  compact : ∀ n, HasCompactSupport (χ*θ n)
  support : ∀ n, tsupport (χ*θ n) ⊆ S
  range : ∀ n, ∀ x ∈ S, θ n x ∈ Icc (0:ℝ) 1
  limit : ∀ x ∈ S, Tendsto (fun n => θ n x) atTop (𝓝 1)
  pos : ∀ n, 0 ≤ ε n
  rate : Tendsto ε atTop (𝓝 0)
  diff : ∀ n, ∀ᵐ x ∂μ.restrict S, DifferentiableAt ℝ (θ n) x ∧
    ‖fderiv ℝ (θ n) x‖ ≤ ε n * |ρ x|


variable [μ.IsAddRightInvariant]

/-- Absolute integrability before the transverse cutoff is removed. -/
theorem fixed_integrable [SFinite μ] {D : ℝ}
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (hh : h ≠ 0) (hseg : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T)
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x ∈ S, speed χ x ≤ D)
    (hρ : ContinuousOn ρ T)
    (hgrad : IntegrableOn (fun x => ‖fderiv ℝ q x‖ ^ 2) T μ)
    (hpot : IntegrableOn (fun x => ‖ρ x • q x‖ ^ 2) T μ)
    (hk : 0 < k) (hc : 0 ≤ C) :
    IntegrableOn (expense q v χ ρ C h) S μ ∧
    IntegrableOn (plaqueTest q v χ (speed χ) ρ k (2*C) h) S μ := by
  have hsub : S ⊆ T := fun x hx => by simpa using hseg x hx 0 (left_mem_Icc.mpr zero_le_one)
  have hm : MapsTo (fun x => x + h • v) S T := fun x hx => by
    simpa using hseg x hx 1 (right_mem_Icc.mpr zero_le_one)
  have hD := hq.continuousOn_fderiv_of_isOpen ho (by norm_num)
  have hχc := hχ.continuous.continuousOn (s := S)
  have hχ' (x : X) (hx : x ∈ S) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχb x hx).1]
    exact (hχb x hx).2
  have hi := Integrable.add (fixed_step hs hsub hm hχc hχ' hD hgrad)
    (fixed_step hs hsub hm hχc hχ' (hρ.smul hq.continuousOn) hpot)
  refine ⟨(hi.add (hgrad.mono_set hsub)).const_mul _,?_⟩
  have hdir : IntegrableOn (fun x => ‖fderiv ℝ q x v‖^2) T μ := by
    apply (Integrable.mul_const hgrad (‖v‖^2)).mono'
      ((hD.clm_apply continuousOn_const).norm.pow 2 |>.aestronglyMeasurable ho.measurableSet)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ q x).le_opNorm v) 2
  have hstep := (difference_quotient_L2 hs ho (hq.of_le (by norm_num)) hh hseg hdir).1
  have hc' : ContinuousOn (speed χ) S := (hχ.continuous_fderiv le_rfl).norm.continuousOn
  have hz := hc'.mul (continuous_plaqueDiff hsub hm hq.continuousOn).norm
  have hi' : IntegrableOn (fun x => (speed χ x * ‖plaqueDiff q v h x‖)^2) S μ := by
    refine (Integrable.const_mul hstep (D^2)).mono' ((hz.pow 2).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hdχ x hx) 2)
      (sq_nonneg _)
  have iab := Integrable.add (hgrad.mono_set hsub) (hpot.mono_set hsub)
  have hj := (hi.const_mul k).add (((hi.add iab).add (hi'.const_mul 2)).const_mul (2*C))
  have hu := hχc.mul (continuous_plaqueDiff hsub hm hD).norm
  have hw := hχc.mul (continuous_plaqueDiff hsub hm (hρ.smul hq.continuousOn)).norm
  have ha := (hD.mono hsub).norm
  have hb := ((hρ.smul hq.continuousOn).mono hsub).norm
  refine hj.mono' ?_ (Eventually.of_forall fun _ => test_bound hk (mul_nonneg zero_le_two hc)
    _ _ _ _ _)
  exact (((continuousOn_const (c := k)).mul ((hu.pow 2).add (hw.pow 2))).sub
    ((continuousOn_const (c := 2*C)).mul (((hu.abs.add hz.abs).mul (ha.abs.add hz.abs)).add
      (hw.abs.mul hb.abs)))).aestronglyMeasurable hs

/-- The weak inequality without θ. At this stage h is still fixed. -/
theorem Weak.plaque_test [SFinite μ] {D : ℝ} (w : Weak μ T A b ρ q)
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (hh : h ≠ 0) (hseg : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (h • v) ∈ T)
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x ∈ S, speed χ x ≤ D) (hρ : ContinuousOn ρ T)
    (hinv : ∀ x ∈ S, ρ (x+h • v) = ρ x)
    (hgrad : IntegrableOn (fun x => ‖fderiv ℝ q x‖ ^ 2) T μ)
    (hpot : IntegrableOn (fun x => ‖ρ x • q x‖ ^ 2) T μ)
    (hk : 0 < k) (hc : 0 ≤ C) (hM : ∀ x ∈ T, |q x| ≤ M)
    (a : ∀ x ∈ S, Coeff (A x) (A (x+h • v)) (b x) (b (x+h • v)) k C M h)
    (H : Cutoffs μ S χ ρ) :
    (∫ x in S, plaqueTest q v χ (speed χ) ρ k (2*C) h x ∂μ) ≤ 0 := by
  have hsub : S ⊆ T := fun x hx => by simpa using hseg x hx 0 (left_mem_Icc.mpr zero_le_one)
  have hm : MapsTo (fun x => x + h • v) S T := fun x hx => by
    simpa using hseg x hx 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨ig,it⟩ := fixed_integrable hs ho hq hh hseg hχ hχb hdχ hρ hgrad hpot hk hc
  have he (n : ℕ) := w.difference (h • v) h
    (test_lipschitz ho (hq.of_le (by norm_num)) hsub hm hχ (H.lip n) (H.support n))
    (test_compact (H.compact n)) (test_support.trans (H.support n)) hsub hm
  refine remove_cutoffs (W := fun n => cutoffTerm A b ρ q χ (H.θ n) v h)
    it ig (fun n => (H.lip n).continuous.aestronglyMeasurable) ?_ ?_ H.rate
    (fun n => (he n).1) (fun n => (he n).2) ?_
  · intro n
    filter_upwards [ae_restrict_mem hs] with x hx
    exact H.range n x hx
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact H.limit x hx
  · intro n
    have hd := hq.differentiableOn (by norm_num)
    filter_upwards [ae_restrict_mem hs,H.diff n] with x hx hx'
    exact comparison (a x hx) hc (H.pos n) (hM x (hsub hx)) (hM _ (hm hx))
      (hd.differentiableAt (ho.mem_nhds (hsub hx))) (hd.differentiableAt (ho.mem_nhds (hm hx)))
      (hχb x hx) (H.range n x hx) (hχ.differentiable le_rfl x) hx'.1 (hinv x hx) hx'.2

/-- Proposition 5.2 from the weak divergence equation (5.2). Neither
a finite-difference test inequality nor a second-order energy bound
is an input. The transverse cutoff is removed separately at each step. -/
theorem Weak.plaque_energy [SFinite μ] {D : ℝ} {r : ℕ → ℝ} (w : Weak μ T A b ρ q)
    (hs : MeasurableSet S) (ho : IsOpen T) (hq : ContDiffOn ℝ 2 q T)
    (hr : ∀ n, r n ≠ 0) (hr0 : Tendsto r atTop (𝓝[≠] 0))
    (hseg : ∀ n, ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, x + t • (r n • v) ∈ T)
    (hχ : ContDiff ℝ 1 χ) (hχb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hdχ : ∀ x ∈ S, speed χ x ≤ D) (hρ : ContinuousOn ρ T)
    (hinv : ∀ n, ∀ x ∈ S, ρ (x+r n • v) = ρ x)
    (hgrad : IntegrableOn (fun x => ‖fderiv ℝ q x‖ ^ 2) T μ)
    (hpot : IntegrableOn (fun x => ‖ρ x • q x‖ ^ 2) T μ)
    (hk : 0 < k) (hc : 0 ≤ C) (hM : ∀ x ∈ T, |q x| ≤ M)
    (a : ∀ n, ∀ x ∈ S, Coeff (A x) (A (x+r n • v)) (b x) (b (x+r n • v)) k C M (r n))
    (H : Cutoffs μ S χ ρ) :
    IntegrableOn (fun x => (χ x * ‖fderiv ℝ (fderiv ℝ q) x v‖)^2 +
      (χ x * ‖ρ x • fderiv ℝ q x v‖)^2) S μ := by
  have hχc : ContinuousOn (speed χ) S := (hχ.continuous_fderiv le_rfl).norm.continuousOn
  refine Levi.Transverse.plaque_energy (D := D) hs ho hq hr hr0 hseg hχ.continuous.continuousOn ?_
    hχc ?_ hρ hinv hgrad hpot hk (mul_nonneg zero_le_two hc) ?_
  · intro x hx
    rw [abs_of_nonneg (hχb x hx).1]
    exact (hχb x hx).2
  · intro x hx
    rw [abs_of_nonneg (show 0 ≤ speed χ x from norm_nonneg _)]
    exact hdχ x hx
  · intro n
    exact w.plaque_test hs ho hq (hr n) (hseg n) hχ hχb hdχ hρ (hinv n)
      hgrad hpot hk hc hM (a n) H

end Levi.Transverse.Plaque
