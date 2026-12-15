import Mathlib.Analysis.Calculus.ContDiff.Operations
import Levi.PlaqueTest
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Translating compact tests of the scalar divergence equation

The domain T can have an arbitrary transverse deleted set. The translated
support, rather than the whole of T, must remain in T.
-/
noncomputable section
namespace Levi.Transverse.Plaque
open Filter Function MeasureTheory Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Cot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

def pairing (A : X → Bilinear (Cot X)) (b ρ q φ : X → ℝ) (x : X) :=
  A x (fderiv ℝ q x) (fderiv ℝ φ x) + b x * ρ x ^ 2 * reaction (q x) * φ x

/-- Equation (5.2) in weak form. The functions on the complement of T
do not matter because the test and its derivative vanish there. -/
def Weak [MeasurableSpace X] (μ : Measure X) (T : Set X)
    (A : X → Bilinear (Cot X)) (b ρ q : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, LocallyLipschitz φ → HasCompactSupport φ → tsupport φ ⊆ T →
    Integrable (pairing A b ρ q φ) μ ∧ (∫ x, pairing A b ρ q φ x ∂μ) = 0

variable {T S : Set X} {A : X → Bilinear (Cot X)} {b ρ q φ χ θ : X → ℝ} {h : ℝ} {v x : X}

def shifted (A : X → Bilinear (Cot X)) (b ρ q : X → ℝ) (u : X)
    (φ : X → ℝ) (x : X) :=
  A (x+u) (fderiv ℝ q (x+u)) (fderiv ℝ φ x) +
    b (x+u) * ρ (x+u)^2 * reaction (q (x+u)) * φ x

omit [NormedSpace ℝ X] in
private theorem translate_support (u : X) (hφ : tsupport φ ⊆ S)
    (hm : MapsTo (fun x => x+u) S T) :
    tsupport (fun x => φ (x + -u)) ⊆ T := by
  intro x hx
  have hi : x + -u ∈ tsupport φ := by
    by_contra h
    have he : (fun y => φ (y + -u)) =ᶠ[𝓝 x] 0 :=
      (continuousAt_id.add (continuousAt_const (y := -u))).tendsto.eventually
        (not_mem_tsupport_iff_eventuallyEq.mp h)
    exact not_mem_tsupport_iff_eventuallyEq.mpr he hx
  simpa using hm (hφ hi)

private theorem shifted_zero (u : X) (hφ : tsupport φ ⊆ S) (hx : x ∉ S) :
    shifted A b ρ q u φ x = 0 := by
  have he := not_mem_tsupport_iff_eventuallyEq.mp (mt (@hφ x) hx)
  have hd : fderiv ℝ φ x = 0 := by rw [he.fderiv_eq,fderiv_zero]; rfl
  simp only [shifted,hd,map_zero,he.eq_of_nhds,Pi.zero_apply,mul_zero,add_zero]

theorem Weak.translated [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddRightInvariant] (w : Weak μ T A b ρ q) (u : X)
    (hd : LocallyLipschitz φ) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ S)
    (hm : MapsTo (fun x => x + u) S T) :
    IntegrableOn (shifted A b ρ q u φ) S μ ∧ (∫ x in S, shifted A b ρ q u φ x ∂μ) = 0 := by
  let ψ := fun x => φ (x + -u)
  have hc' : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight (-u))
  have hd' : LocallyLipschitz ψ := hd.comp
    ((contDiff_id.add (contDiff_const (c := -u)) : ContDiff ℝ 1 (fun x : X => x + -u)).locallyLipschitz)
  obtain ⟨hi,hz⟩ := w ψ hd' hc' (translate_support u hφ hm)
  have he : shifted A b ρ q u φ = fun x => pairing A b ρ q ψ (x+u) := by
    funext x
    simp only [shifted,pairing,ψ,fderiv_comp_add_right,add_neg_cancel_right]
  constructor
  · rw [he]
    exact (hi.comp_add_right u).integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => shifted_zero u hφ hx),
      he, integral_add_right_eq_self, hz]

/-- The difference equation follows by a change of variables in a
compactly supported test. No differentiated weak test is needed. -/
theorem Weak.difference [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsAddRightInvariant] (w : Weak μ T A b ρ q) (u : X) (h : ℝ)
    (hd : LocallyLipschitz φ) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ S)
    (hsub : S ⊆ T) (hm : MapsTo (fun x => x + u) S T) :
    let f := fun x => (shifted A b ρ q u φ x - shifted A b ρ q 0 φ x) / h
    IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0 := by
  intro f
  obtain ⟨hi,hz⟩ := w.translated u hd hc hφ hm
  obtain ⟨hi',hz'⟩ := w.translated 0 hd hc hφ (by simpa using hsub)
  refine ⟨(hi.integrable.sub hi'.integrable).div_const h,?_⟩
  dsimp only [f]
  rw [integral_div,integral_sub hi hi',hz,hz',sub_zero,zero_div]

def test (χ θ w : X → ℝ) (x : X) := (χ x * θ x) * (χ x * θ x) * w x

omit [NormedSpace ℝ X] in
theorem test_support {w : X → ℝ} : tsupport (test χ θ w) ⊆ tsupport (χ*θ) :=
  tsupport_mul_subset_left.trans tsupport_mul_subset_left

omit [NormedSpace ℝ X] in
theorem test_compact {w : X → ℝ} (hc : HasCompactSupport (χ*θ)) :
    HasCompactSupport (test χ θ w) := hc.mul_right.mul_right

private theorem lip_mul :
    LocallyLipschitz (fun x : ℝ × ℝ => x.1 * x.2) :=
  (show ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2) from contDiff_fst.mul contDiff_snd).locallyLipschitz

theorem test_lipschitz (ho : IsOpen T) (hq : ContDiffOn ℝ 1 q T)
    (hsub : S ⊆ T) (hm : MapsTo (fun x => x + h • v) S T)
    (hχ : ContDiff ℝ 1 χ) (hθ : LocallyLipschitz θ) (hs : tsupport (χ*θ) ⊆ S) :
    LocallyLipschitz (test χ θ (plaqueDiff q v h)) := by
  intro x
  by_cases hx : x ∈ S
  · have h₁ := hq.contDiffAt (ho.mem_nhds (hsub hx))
    have h₂ : ContDiffAt ℝ 1 (fun y => q (y + h • v)) x :=
      (hq.contDiffAt (ho.mem_nhds (hm hx))).comp x (contDiffAt_id.add contDiffAt_const)
    have h₃ : LocallyLipschitz (χ*θ) := lip_mul.comp (hχ.locallyLipschitz.prodMk hθ)
    have h₄ : ContDiffAt ℝ 1 (plaqueDiff q v h) x := (h₂.sub h₁).const_smul _
    obtain ⟨a,U,hu,ha⟩ := (lip_mul.comp (h₃.prodMk h₃)) x
    obtain ⟨b,V,hv,hb⟩ := h₄.exists_lipschitzOnWith
    let f := fun y => ((χ y*θ y)*(χ y*θ y),plaqueDiff q v h y)
    have hf : LipschitzOnWith (max a b) f (U ∩ V) :=
      (ha.mono inter_subset_left).prodMk (hb.mono inter_subset_right)
    obtain ⟨c,W,hw,hc⟩ := lip_mul (f x)
    have ht := hf.continuousOn.continuousAt (inter_mem hu hv)
    refine ⟨c * (max a b),(U ∩ V) ∩ f ⁻¹' W, inter_mem (inter_mem hu hv)
      (ht.preimage_mem_nhds hw),?_⟩
    exact hc.comp (hf.mono inter_subset_left) ((mapsTo_preimage f W).mono_left inter_subset_right)
  · have hh : x ∉ tsupport (test χ θ (plaqueDiff q v h)) := fun h => hx (hs (test_support h))
    exact ((contDiffAt_const (c := (0:ℝ)) (𝕜 := ℝ) (n := 1)).congr_of_eventuallyEq
      (not_mem_tsupport_iff_eventuallyEq.mp hh)).exists_lipschitzOnWith

theorem test_differential (hd : DifferentiableAt ℝ q x)
    (hd' : DifferentiableAt ℝ q (x+h • v)) (hs : DifferentiableAt ℝ χ x)
    (ht : DifferentiableAt ℝ θ x) :
    fderiv ℝ (test χ θ (plaqueDiff q v h)) x =
      testGrad (χ x) (θ x) (plaqueDiff q v h x) (fderiv ℝ χ x) (fderiv ℝ θ x)
        (plaqueDiff (fderiv ℝ q) v h x) := by
  have h₁ := hs.hasFDerivAt.mul ht.hasFDerivAt
  have h₂ : HasFDerivAt (fun y => q (y+h • v)) (fderiv ℝ q (x+h • v)) x := by
    rw [hasFDerivAt_comp_add_right]
    exact hd'.hasFDerivAt
  have hw := (h₂.sub hd.hasFDerivAt).const_smul h⁻¹
  unfold test plaqueDiff
  rw [((h₁.mul h₁).mul hw).fderiv]
  ext y
  simp only [testGrad,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,smul_eq_mul]
  ring

end Levi.Transverse.Plaque
