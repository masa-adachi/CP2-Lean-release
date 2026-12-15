import Mathlib.Algebra.MvPolynomial.Eval
import Levi.Projective
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

/-!
# Polarization along projective disc lifts

The second slot of a kernel is antiholomorphic. For a diagonal identity
along a disc, compose the lift with the affine map
  z ↦ t (1 + i z) / 2.
Pair its values at z and its conjugate. The result is holomorphic and
vanishes on a real segment. At −i it pairs the original lift at t and 0.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric
open scoped ComplexConjugate

/-- Holomorphy after conjugating the second vector of homogeneous coordinates. -/
def Polarizable (H : Vec → Vec → ℂ) : Prop :=
  ∀ p : Vec × Vec, AnalyticAt ℂ (fun q : Vec × Vec => H q.1 (star q.2)) p

namespace Polarizable
variable {H : Vec → Vec → ℂ}

theorem left (hH : Polarizable H) (w v : Vec) : AnalyticAt ℂ (fun u : Vec => H u w) v := by
  have hp : AnalyticAt ℂ (fun x : Vec => (x, star w)) v :=
    analyticAt_id.prod analyticAt_const
  simpa only [Function.comp_def, star_star] using (hH _).comp hp

/-- Reflection of a holomorphic scalar germ, by the difference quotient. -/
private theorem reflect {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun t => conj (f (conj t))) z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply Complex.continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    intro x hx
    exact fun he => hx ((starRingEnd ℂ).injective he)
  have hd := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).comp hc
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp hd
  suffices HasDerivAt (fun t => conj (f (conj t))) (conj (deriv f (conj z))) z from
    this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' (Eventually.of_forall ?_)
  intro t
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

/-- Holomorphy of the two reflected arguments along the auxiliary disc. -/
theorem reflected (hH : Polarizable H) {u : ℂ → Vec} {z : ℂ}
    (ha : DifferentiableAt ℂ u z) (hb : DifferentiableAt ℂ u (conj z)) :
    DifferentiableAt ℂ (fun t => H (u t) (u (conj t))) z := by
  have hg : DifferentiableAt ℂ (fun t => star (u (conj t))) z := by
    apply differentiableAt_pi.mpr
    intro j
    exact reflect (differentiableAt_pi.mp hb j)
  have hp := ha.prodMk hg
  simpa only [Function.comp_def, star_star] using (hH _).differentiableAt.comp z hp

/-- The identity theorem applied on the real diameter. -/
theorem disc (hH : Polarizable H) {u : ℂ → Vec}
    (hu : ∀ z : ℂ, ‖z‖ < 2 → DifferentiableAt ℂ u z)
    (hz : ∀ z : ℂ, ‖z‖ < 2 → H (u z) (u z) = 0) :
    H (u (-Complex.I)) (u Complex.I) = 0 := by
  let f := fun z : ℂ => H (u z) (u (conj z))
  have hd : DifferentiableOn ℂ f (ball 0 2) := by
    intro z h
    have hn : ‖z‖ < 2 := mem_ball_zero_iff.mp h
    exact (hH.reflected (hu z hn) (hu (conj z) (by rwa [Complex.norm_conj]))).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ f (ball 0 2) := hd.analyticOnNhd isOpen_ball
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    apply Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    intro x hx
    exact fun he => hx (Complex.ofReal_injective he)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (2 : ℝ)))]
      with x hx
    simp only [f, Complex.conj_ofReal]
    exact hz _ (by rw [Complex.norm_real]; exact mem_ball_zero_iff.mp hx)
  have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) hfreq
  have hx := he (show -Complex.I ∈ ball (0 : ℂ) 2 by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_I]; norm_num)
  simpa only [f,map_neg,Complex.conj_I,neg_neg,Pi.zero_apply] using hx

/-- The diagonal equation restricts each small lifted plaque to the
holomorphic zero set obtained by freezing the second argument. -/
theorem polarize (hH : Polarizable H) {v : ℂ → Vec} (hv : AnalyticAt ℂ v 0)
    (hz : ∀ᶠ z in 𝓝 (0 : ℂ), H (v z) (v z) = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), H (v z) (v 0) = 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hv.eventually_analyticAt.and hz)
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with t ht
  let a := fun z : ℂ => t * (1 + Complex.I * z) / 2
  have ha (z : ℂ) (hn : ‖z‖ < 2) : dist (a z) 0 < r := by
    rw [dist_zero_right]
    have ht' := mem_ball_zero_iff.mp ht
    have h1 := norm_add_le (1 : ℂ) (Complex.I * z)
    rw [norm_one, norm_mul, Complex.norm_I, one_mul] at h1
    have h2 : ‖1 + Complex.I * z‖ ≤ 3 := by linarith
    dsimp [a]
    rw [norm_div, norm_mul, Complex.norm_two]
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg t)]
  have hd : Differentiable ℂ a := by
    exact ((differentiable_const _).add (differentiable_id'.const_mul Complex.I) |>.const_mul t).div_const 2
  have he := hH.disc (u := v ∘ a) (fun z h' =>
    (h (ha z h')).1.differentiableAt.comp z (hd z)) (fun z h' => (h (ha z h')).2)
  have h₀ : a (-Complex.I) = t := by
    simp only [a, mul_neg, Complex.I_mul_I, neg_neg]
    ring
  have h₁ : a Complex.I = 0 := by simp [a]
  simpa only [Function.comp_apply,h₀,h₁] using he

section Polynomial
open MvPolynomial

/-- A polynomial in the first coordinates and the conjugates of the
second coordinates covers the usual complexification of a real equation. -/
theorem polynomial (G : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ) :
    Polarizable (fun v w => eval (Sum.elim v (star w)) G) := by
  intro p
  simp only [star_star]
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add g h hg hh => simp only [map_add]; exact hg.add hh
  | mul_X g i hg =>
    simp only [map_mul, eval_X]
    apply AnalyticAt.mul hg
    cases i with
    | inl j =>
      exact ((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp
        (f := fun x : Vec × Vec => x.1) analyticAt_fst
    | inr j =>
      exact ((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp
        (f := fun x : Vec × Vec => x.2) analyticAt_snd

/-- Finite sums of products of a polynomial and a conjugate polynomial
may also be used directly. -/
theorem finite_sum {ι : Type*} [Fintype ι] (G J : ι → MvPolynomial (Fin 3) ℂ) :
    Polarizable (fun v w => ∑ i, eval v (G i) * conj (eval w (J i))) := by
  intro p
  have h₁ (g : MvPolynomial (Fin 3) ℂ) :
      AnalyticAt ℂ (fun q : Vec × Vec => eval q.1 g) p := by
    induction g using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact analyticAt_const
    | add g h hg hh => simp only [map_add]; exact hg.add hh
    | mul_X g j hg =>
      simp only [map_mul, eval_X]
      exact hg.mul (((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp
        (f := fun x : Vec × Vec => x.1) analyticAt_fst)
  have h₂ (g : MvPolynomial (Fin 3) ℂ) :
      AnalyticAt ℂ (fun q : Vec × Vec => conj (eval (star q.2) g)) p := by
    induction g using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact analyticAt_const
    | add g h hg hh => simp only [map_add]; exact hg.add hh
    | mul_X g j hg =>
      simp only [map_mul, eval_X, Pi.star_apply, Complex.star_def, Complex.conj_conj]
      exact hg.mul (((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp
        (f := fun x : Vec × Vec => x.2) analyticAt_snd)
  exact Finset.analyticAt_sum _ fun i _ => (h₁ (G i)).mul (h₂ (J i))

end Polynomial
/-- Reality on the diagonal implies Hermitian symmetry. Interpolate
between two arbitrary vectors at the conjugate parameters −i and i. -/
theorem hermitian (hH : Polarizable H) (hreal : ∀ v, (H v v).im = 0)
    (v w : Vec) : H v w = star (H w v) := by
  let u : ℂ → Vec := fun z => ((1 + Complex.I * z)/2) • v +
    ((1 - Complex.I * z)/2) • w
  have hu : Differentiable ℂ u := by
    have h : Differentiable ℂ (fun z : ℂ => Complex.I * z) := differentiable_id'.const_mul Complex.I
    exact (((differentiable_const _).add h |>.div_const 2).smul_const v).add
      (((differentiable_const _).sub h |>.div_const 2).smul_const w)
  let f := fun z : ℂ => H (u z) (u (conj z))
  let g := fun z : ℂ => f z - conj (f (conj z))
  have hf : Differentiable ℂ f := fun z => hH.reflected (hu z) (hu (conj z))
  have hg : Differentiable ℂ g := fun z => (hf z).sub (reflect (hf (conj z)))
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    apply Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    intro x hx
    exact fun he => hx (Complex.ofReal_injective he)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    apply Eventually.of_forall
    intro x
    simp only [g,f,Complex.conj_ofReal,Complex.conj_eq_iff_im.mpr (hreal _),sub_self]
  have hh : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hz := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ _) hfreq (mem_univ (-Complex.I))
  have h2 : ((1 : ℂ)+1)/2 = 1 := by norm_num
  have hu₁ : u (-Complex.I) = v := by simp [u, h2]
  have hu₂ : u Complex.I = w := by simp [u, h2]
  simpa only [g, f, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    hu₁, hu₂, Pi.zero_apply, sub_eq_zero] using hz

end Polarizable
end Levi.CP2
