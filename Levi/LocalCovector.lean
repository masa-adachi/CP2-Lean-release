import Levi.ProjectiveTools
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Covectors of holomorphic first integrals on the affine cone -/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {I : Type*} {B : Boxes P I}

def ConeAtlas (B : Boxes P I) : Prop :=
  ∀ i v, v ≠ 0 → point v ∈ (B.e i).source → AnalyticAt ℂ (B.e i ∘ point) v

def coeffT (B : Boxes P I) (i : I) (v : Vec) : Vec :=
  fun j => fderiv ℂ (B.t i ∘ point) v (Pi.single j 1)

theorem coeffT_apply (B : Boxes P I) (i : I) (v u : Vec) :
    ∑ j, coeffT B i v j * u j = fderiv ℂ (B.t i ∘ point) v u := by
  have hu : ∑ j, u j • (Pi.single j 1 : Vec) = u := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← hu,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

/-- The pullback of each first integral is holomorphic on the cone. -/
theorem ConeAtlas.transverse (ha : ConeAtlas B) (i : I) {v : Vec}
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    AnalyticAt ℂ (B.t i ∘ point) v :=
  analyticAt_snd.comp (ha i v hv hi)

theorem ConeAtlas.coeff_analytic (ha : ConeAtlas B) (i : I) (v : Vec)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) : AnalyticAt ℂ (coeffT B i) v := by
  exact AnalyticAt.pi (f := fun j w => coeffT B i w j) fun j =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : Vec)).analyticAt _).comp (ha.transverse i hv hi).fderiv

/-- Normalize the lift of an inverse box at any prescribed representative.
The section equation holds on a neighbourhood, allowing differentiation
in either the transverse or the horizontal coordinate. -/
theorem LiftedBoxes.sectionThrough (hb : LiftedBoxes B) (i : I) {v : Vec}
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) :
    ∃ f : ℂ × ℂ → Vec, f (B.e i (point v)) = v ∧ AnalyticAt ℂ f (B.e i (point v)) ∧
      ∀ᶠ w in 𝓝 (B.e i (point v)), f w ≠ 0 ∧ point (f w) ∈ (B.e i).source ∧
        B.e i (point (f w)) = w := by
  obtain ⟨u, hu, he⟩ := hb i _ hi
  obtain ⟨hn, he₀⟩ := he.self_of_nhds
  obtain ⟨c, hc, hvu⟩ := (mk_eq_iff hn hv).mp
    (he₀.trans (((B.e i).left_inv hi).trans (point_eq hv)))
  refine ⟨fun w => c • u w, hvu.symm, (analyticAt_const (v := c)).smul hu, ?_⟩
  filter_upwards [he, (B.e i).open_target.eventually_mem ((B.e i).map_source hi)] with w hw hwt
  obtain ⟨hnw, hew⟩ := hw
  refine ⟨smul_ne_zero hc hnw, ?_⟩
  rw [point_smul hnw hc, point_eq hnw, hew]
  exact ⟨(B.e i).map_target hwt, (B.e i).right_inv hwt⟩

/-- The transverse derivative is nonzero because it takes the value 1
on the lift of the second coordinate vector. -/
theorem ConeAtlas.coeff_ne (ha : ConeAtlas B) (hb : LiftedBoxes B) (i : I) (v : Vec)
    (hv : v ≠ 0) (hi : point v ∈ (B.e i).source) : coeffT B i v ≠ 0 := by
  let z := B.e i (point v)
  obtain ⟨f, hf, hd, hr⟩ := hb.sectionThrough i hv hi
  have ht : DifferentiableAt ℂ (B.t i ∘ point) (f z) := by
    rw [show f z = v from hf]
    exact (ha.transverse i hv hi).differentiableAt
  have hs : (B.t i ∘ point) ∘ f =ᶠ[𝓝 z] Prod.snd :=
    hr.mono fun _ hw => congrArg Prod.snd hw.2.2
  have h := (ht.hasFDerivAt.comp z hd.differentiableAt.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq hs)
  have h1 : fderiv ℂ (B.t i ∘ point) (f z) (fderiv ℂ f z (0,1)) = 1 :=
    DFunLike.congr_fun h (0,1)
  intro hz
  rw [show f z = v from hf, ← coeffT_apply, hz] at h1
  simp at h1

end Levi.CP2
