import Levi.PlaqueFirst
import Levi.EllipticFields

/-!
# Metric control of the local gradient from the symbol of the Laplacian

The quadratic product identity for the scalar Laplacian identifies the
squared gradient norm with the quadratic form of its principal symbol.
This yields the local comparison used in (5.1) on a single neighborhood
for all smooth functions.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Set Filter Topology Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {ι : Type*} [Fintype ι]

theorem divFlux_sq (B : Basis ι ℝ X) {A : X → Bilinear (Cot X)} {f : X → ℝ} {x : X}
    (hA : ContDiffAt ℝ 1 A x) (hf : ContDiffAt ℝ 2 f x) :
    divFlux B A (fun y => f y * f y) x =
      2 * f x * divFlux B A f x + 2 * A x (fderiv ℝ f x) (fderiv ℝ f x) := by
  let g (i : ι) (y : X) := A y (fderiv ℝ f y) (B.coord i).toContinuousLinearMap
  have hg (i : ι) : DifferentiableAt ℝ (g i) x := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
    exact ((hA.clm_apply hd).clm_apply contDiffAt_const).differentiableAt le_rfl
  have he (i : ι) :
      fderiv ℝ (fun y => A y (fderiv ℝ (fun y => f y * f y) y)
        (B.coord i).toContinuousLinearMap) x (B i) =
        2 * f x * fderiv ℝ (g i) x (B i) + 2 * (g i x * fderiv ℝ f x (B i)) := by
    have hh : (fun y => A y (fderiv ℝ (fun y => f y * f y) y) (B.coord i).toContinuousLinearMap)
        =ᶠ[𝓝 x] fun y => f y * (g i y + g i y) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      have hd := hy.differentiableAt (by norm_num)
      simp only [g,fderiv_mul hd hd,map_add,map_smul,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,mul_add]
    rw [hh.fderiv_eq,fderiv_mul (hf.differentiableAt (by norm_num)) ((hg i).add (hg i)),
      fderiv_add (hg i) (hg i)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [flux_components B (A x (fderiv ℝ f x)) (fderiv ℝ f x),divFlux,divFlux,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => he i)

end Levi.Transverse.Plaque

namespace Levi.CP2
open Set Filter Topology Metric Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped Manifold ContDiff

local notation "X" => ℂ × ℂ
variable {I : Type*} {B : Boxes P I} {x : P} {i : I} {Δ N : Operator} {d : ℕ} {F : Form d}
    {ι : Type*} [Fintype ι]

/-- The sign of the gradient norm and the product rule for the scalar Laplacian. -/
def GradientIdentity (Δ N : Operator) : Prop :=
  ∀ (x : P) (f : P → ℝ), SmoothScalarAt f x → 0 ≤ N f x ∧
    Δ (fun y => f y * f y) x = 2 * f x * Δ f x + 2 * (N f x)^2

/-- A continuous positive definite symbol bounds the coordinate differential
on a neighborhood independent of the particular smooth function. The scalar
factor permits a volume-weighted symbol. -/
theorem gradient_bound_of_symbol
    {V : Set X} (hv : V ∈ 𝓝 (B.e i x))
    {G : X → Bilinear (Cot X)} {J : X → ℝ}
    (hg : ContinuousOn G V) (hp : ∀ z ∈ V, ∀ l ≠ 0, 0 < G z l l)
    (hj : ContinuousOn J V)
    (hs : ∀ z ∈ V, ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm z) →
      0 ≤ N f ((B.e i).symm z) ∧
        let l := fderiv ℝ (fun y => f ((B.e i).symm y)) z
        G z l l = J z * (N f ((B.e i).symm z))^2) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (B.e i x), ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm z) →
      ‖fderiv ℝ (fun y => f ((B.e i).symm y)) z‖ ≤ C * N f ((B.e i).symm z) := by
  obtain ⟨U,⟨hu,hc⟩,ht⟩ := (compact_basis_nhds _).mem_iff.mp hv
  obtain ⟨k,hk,he⟩ := elliptic_of_compact hc (hg.mono ht) (fun z hz => hp z (ht hz))
  obtain ⟨M,hm⟩ := hc.exists_bound_of_continuousOn (hj.mono ht)
  have hm₀ : 0 ≤ M := (norm_nonneg _).trans (hm _ (mem_of_mem_nhds hu))
  refine ⟨Real.sqrt (M / k),?_⟩
  filter_upwards [hu] with z hz
  intro f hf
  obtain ⟨hn,hs'⟩ := hs z (ht hz) f hf
  let l := fderiv ℝ (fun y => f ((B.e i).symm y)) z
  have hb := he z hz l
  have hJ : J z ≤ M := (le_abs_self _).trans (by simpa using hm z hz)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hn)).mp
  rw [mul_pow,Real.sq_sqrt (div_nonneg hm₀ hk.le),div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm]
  exact hb.trans (hs'.le.trans (mul_le_mul_of_nonneg_right hJ (sq_nonneg _)))

variable {G : I → X → Bilinear (Cot X)} {J : I → X → ℝ}

theorem controlsGradient_of_symbol
    (hg : ∀ i, ContinuousOn (G i) (B.e i).target)
    (hp : ∀ i z, z ∈ (B.e i).target → ∀ l ≠ 0, 0 < G i z l l)
    (hj : ∀ i, ContinuousOn (J i) (B.e i).target)
    (hs : ∀ i z, z ∈ (B.e i).target → ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm z) →
      0 ≤ N f ((B.e i).symm z) ∧
        let l := fderiv ℝ (fun y => f ((B.e i).symm y)) z
        G i z l l = J i z * (N f ((B.e i).symm z))^2) :
    ControlsGradient B N := by
  intro i x hi
  exact gradient_bound_of_symbol (B := B) (i := i) (x := x) ((B.e i).open_target.mem_nhds ((B.e i).map_source hi))
    (hg i) (hp i) (hj i) (hs i)

/-- Specialization to the divergence formula of the metric Laplacian. -/
theorem Presents.controlsGradient_of_divFlux (h : Presents F B) (c : Basis ι ℝ X)
    (hN : GradientIdentity Δ N)
    (hg : ∀ i, ContDiffOn ℝ 1 (G i) (B.e i).target)
    (hp : ∀ i z, z ∈ (B.e i).target → ∀ l ≠ 0, 0 < G i z l l)
    (hj : ∀ i, ContinuousOn (J i) (B.e i).target)
    (hop : ∀ i z, z ∈ (B.e i).target → ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm z) →
      divFlux c (G i) (fun y => f ((B.e i).symm y)) z = J i z * Δ f ((B.e i).symm z)) :
    ControlsGradient B N := by
  refine controlsGradient_of_symbol (fun i => (hg i).continuousOn) hp hj ?_
  intro i z hz f hf
  obtain ⟨hn,he⟩ := hN _ f hf
  refine ⟨hn,?_⟩
  have hs := h.weight_pull_box ((B.e i).map_target hz) hf
  rw [(B.e i).right_inv hz] at hs
  have hs' : ContDiffAt ℝ 2 (fun y => f ((B.e i).symm y)) z :=
    hs.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hdiv := divFlux_sq c ((hg i).contDiffAt ((B.e i).open_target.mem_nhds hz)) hs'
  have hf' : SmoothScalarAt (fun y => f y * f y) ((B.e i).symm z) := hf.mul hf
  rw [hop i z hz f hf,hop i z hz _ hf',he] at hdiv
  dsimp only
  linarith only [hdiv]

end Levi.CP2
