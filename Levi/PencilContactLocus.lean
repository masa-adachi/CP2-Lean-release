import Levi.PencilDivisor
import Levi.PencilNormalForm
import Levi.ProjectiveTools

/-!
# The real contact locus of the centered pencil

Represent the projective contact set on the unit sphere. Exclusion of
the center and of contacts on the distinguished line permits division
by the second homogeneous coordinate on the entire compact set.
In the affine chart the vertical derivative of a real first integral
is a unit times the vertical coefficient of the form. Simplicity of the
latter therefore supplies the second derivative in the local normal form.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {K : Set P}

/-- Real contacts in the chart [z : 1 : w]. -/
def contactLocus (F : Form d) (K : Set P) : Set (ℂ × ℂ) :=
  {p | point ![p.1,1,p.2] ∈ K ∧ F.A ![p.1,1,p.2] 2 = 0}

/-- The exceptional set of real contact parameters. -/
def contactValues (F : Form d) (K : Set P) : Set ℂ :=
  Prod.fst '' contactLocus F K

/-- A real submersive first integral in coordinates translated by p.
Only its vertical derivative is needed for the description of contacts. -/
def RealStraightening (F : Form d) (K : Set P) (p : ℂ × ℂ) : Prop :=
  ∃ v g : ℂ × ℂ → ℂ, AnalyticAt ℂ v 0 ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
    fderiv ℂ v 0 ≠ 0 ∧
    (contactW v =ᶠ[𝓝 0] fun a => g a * F.A ![(a+p).1,1,(a+p).2] 2) ∧
    ∀ᶠ a in 𝓝 (0 : ℂ × ℂ), point ![(a+p).1,1,(a+p).2] ∈ K → (v a).im = 0

/-- Geometric hypotheses on the real set and the centered form. -/
structure ContactGeometry (F : Form d) (K : Set P) : Prop where
  compact : IsCompact K
  offCenter : point ![0,0,1] ∉ K
  distinguished : ∀ w : ℂ, point ![1,0,w] ∈ K → F.A ![1,0,w] 2 ≠ 0
  simple : ∀ p ∈ contactLocus F K,
    fderiv ℂ (fun a : ℂ × ℂ => F.A ![a.1,1,a.2] 2) p (0,1) ≠ 0
  straighten : ∀ p ∈ contactLocus F K, RealStraightening F K p

private theorem contact_chart_ne
    (hc : point ![0,0,1] ∉ K)
    (hd : ∀ w : ℂ, point ![1,0,w] ∈ K → F.A ![1,0,w] 2 ≠ 0)
    {v : Vec} (hv : v ≠ 0) (hk : point v ∈ K) (hz : F.A v 2 = 0) : v 1 ≠ 0 := by
  intro h₁
  by_cases h₀ : v 0 = 0
  · have h₂ : v 2 ≠ 0 := by
      intro h
      apply hv
      funext i
      match i with
      | 0 => exact h₀
      | 1 => exact h₁
      | 2 => exact h
    have he : (v 2)⁻¹ • v = (![0,0,1] : Vec) := by
      funext i
      match i with
      | 0 => simp [h₀]
      | 1 => simp [h₁]
      | 2 => simp [h₂]
    apply hc
    rwa [← he,point_smul hv (inv_ne_zero h₂)]
  · have he : (v 0)⁻¹ • v = (![1,0,v 2 / v 0] : Vec) := by
      funext i
      match i with
      | 0 => simp [h₀]
      | 1 => simp [h₁]
      | 2 => simp [div_eq_inv_mul]
    apply hd (v 2 / v 0)
    · rwa [← he,point_smul hv (inv_ne_zero h₀)]
    · rw [← he,F.hom,hz,mul_zero]

/-- Compactness needs neither a local first integral nor simplicity. -/
theorem compact_contactLocus (hk : IsCompact K) (hc : point ![0,0,1] ∉ K)
    (hd : ∀ w : ℂ, point ![1,0,w] ∈ K → F.A ![1,0,w] 2 ≠ 0) :
    IsCompact (contactLocus F K) := by
  let S : Set (Metric.sphere (0 : Vec) 1) := {v | unit v ∈ K ∧ F.A v.val 2 = 0}
  have hS : IsCompact S :=
    ((hk.isClosed.preimage continuous_unit).inter
      (isClosed_eq ((F.entire 2).continuous.comp continuous_subtype_val) continuous_const)).isCompact
  have hs (v : Metric.sphere (0 : Vec) 1) : point v.val = unit v :=
    point_eq (sphere_ne v.property)
  have hn (v) (hv : v ∈ S) : v.val 1 ≠ 0 :=
    contact_chart_ne hc hd (sphere_ne v.property) (by rw [hs]; exact hv.1) hv.2
  let φ := fun v : Metric.sphere (0 : Vec) 1 => (v.val 0 / v.val 1, v.val 2 / v.val 1)
  have hφ : ContinuousOn φ S := by
    have he (i : Fin 3) : Continuous (fun v : Metric.sphere (0 : Vec) 1 => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((he 0).continuousOn.div (he 1).continuousOn hn).prodMk
      ((he 2).continuousOn.div (he 1).continuousOn hn)
  have hEq : φ '' S = contactLocus F K := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      have h := hn v hv
      have he : (v.val 1)⁻¹ • v.val = (![(φ v).1,1,(φ v).2] : Vec) := by
        funext i
        match i with
        | 0 => simp [φ,div_eq_inv_mul]
        | 1 => simp [h]
        | 2 => simp [φ,div_eq_inv_mul]
      constructor
      · rw [← he,point_smul (sphere_ne v.property) (inv_ne_zero h),hs]
        exact hv.1
      · rw [← he,F.hom,hv.2,mul_zero]
    · intro hp
      let w : Vec := ![p.1,1,p.2]
      have hw : w ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
      obtain ⟨v,hv⟩ := unit_surjective (point w)
      obtain ⟨c,hc',he⟩ := (mk_eq_iff hw (sphere_ne v.property)).mp
        ((point_eq hw).symm.trans hv.symm)
      refine ⟨v,⟨?_,?_⟩,?_⟩
      · rw [hv]
        exact hp.1
      · rw [he,F.hom,show F.A w 2 = 0 from hp.2,mul_zero]
      · simp [φ,he,w,hc',mul_div_cancel_left₀]
  rw [← hEq]
  exact hS.image_of_continuousOn hφ

private theorem nonzero_horizontal {v : ℂ × ℂ → ℂ}
    (hn : fderiv ℂ v 0 ≠ 0) (hw : contactW v 0 = 0) :
    fderiv ℂ v 0 (1,0) ≠ 0 := by
  intro hz
  apply hn
  apply ContinuousLinearMap.ext
  rintro ⟨z,w⟩
  have hzw : (z,w) = z • ((1,0) : ℂ × ℂ) + w • ((0,1) : ℂ × ℂ) := by simp
  rw [hzw,map_add,map_smul,map_smul,hz,show fderiv ℂ v 0 (0,1) = 0 from hw]
  simp

/-- A nonsingular contact has nonzero horizontal coefficient by the Euler
identity. Dividing the horizontal derivative of the first integral by this
coefficient constructs the holomorphic unit, with no choice of gauge. -/
theorem RealStraightening.of_firstIntegral {p : ℂ × ℂ}
    (hp : p ∈ contactLocus F K) (hreg : F.A ![p.1,1,p.2] ≠ 0)
    {v : ℂ × ℂ → ℂ} (hv : AnalyticAt ℂ v 0) (hn : fderiv ℂ v 0 ≠ 0)
    (hker : ∀ᶠ a in 𝓝 (0 : ℂ × ℂ),
      fderiv ℂ v a (F.A ![(a+p).1,1,(a+p).2] 2, -F.A ![(a+p).1,1,(a+p).2] 0) = 0)
    (hr : ∀ᶠ a in 𝓝 (0 : ℂ × ℂ), point ![(a+p).1,1,(a+p).2] ∈ K → (v a).im = 0) :
    RealStraightening F K p := by
  let A := fun a : ℂ × ℂ => F.A ![(a+p).1,1,(a+p).2]
  let Q := fun a => A a 0
  let H := fun a => fderiv ℂ v a (1,0)
  have hA : A 0 = F.A ![p.1,1,p.2] := by simp [A]
  have hz : A 0 2 = 0 := by rw [hA]; exact hp.2
  have hq : Q 0 ≠ 0 := by
    intro h
    change A 0 0 = 0 at h
    rw [hA] at h hz
    have he := F.radial ![p.1,1,p.2]
    simp [Fin.sum_univ_three,h,hz] at he
    apply hreg
    funext i
    match i with
    | 0 => exact h
    | 1 => exact he
    | 2 => exact hz
  have hQ : AnalyticAt ℂ Q 0 := by
    apply (F.analytic 0 _).comp (f := fun a : ℂ × ℂ => ![(a+p).1,1,(a+p).2])
    refine AnalyticAt.pi (f := fun i (a : ℂ × ℂ) => ![(a+p).1,1,(a+p).2] i) ?_
    intro i
    match i with
    | 0 => exact analyticAt_fst.add analyticAt_const
    | 1 => exact analyticAt_const
    | 2 => exact analyticAt_snd.add analyticAt_const
  have hH : AnalyticAt ℂ H 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp hv.fderiv
  have he : ∀ᶠ a in 𝓝 (0 : ℂ × ℂ), contactW v a = H a / Q a * A a 2 := by
    filter_upwards [hker,hQ.continuousAt.eventually_ne hq] with a ha hne
    change fderiv ℂ v a (A a 2,-Q a) = 0 at ha
    have hdecomp : (A a 2,-Q a) = A a 2 • ((1,0) : ℂ × ℂ) +
        (-Q a) • ((0,1) : ℂ × ℂ) := by simp
    rw [hdecomp,map_add,map_smul,map_smul] at ha
    change A a 2 * H a + -Q a * contactW v a = 0 at ha
    field_simp
    linear_combination -ha
  have hw : contactW v 0 = 0 := by rw [he.self_of_nhds,hz,mul_zero]
  exact ⟨v,fun a => H a / Q a,hv,hH.div hQ hq,
    div_ne_zero (nonzero_horizontal hn hw) hq,hn,he,hr⟩

namespace ContactGeometry

variable (h : ContactGeometry F K)
include h

theorem compact_locus : IsCompact (contactLocus F K) :=
  compact_contactLocus h.compact h.offCenter h.distinguished

theorem compact_values : IsCompact (contactValues F K) :=
  h.compact_locus.image continuous_fst

/-- At a contact, the unit contributes no derivative term, and the nonzero
differential of the first integral is necessarily horizontal. -/
theorem real_contact (x : ↥(contactLocus F K)) :
    RealContactAt (fun y : ↥(contactLocus F K) => y.val.1) x := by
  let p := x.val
  let c := fun y : ↥(contactLocus F K) => y.val - p
  let T := fun a : ℂ × ℂ => a + p
  let B := fun a : ℂ × ℂ => F.A ![a.1,1,a.2] 2
  obtain ⟨v,g,hv,hg,hg₀,hn,he,hr⟩ := h.straighten p x.property
  change contactW v =ᶠ[𝓝 0] fun a => g a * (B ∘ T) a at he
  have ht : AnalyticAt ℂ T 0 := analyticAt_id.add analyticAt_const
  have hT : T 0 = p := zero_add _
  have hb : DifferentiableAt ℂ B (T 0) := affine_diff F _ 2
  have hb₀ : (B ∘ T) 0 = 0 := by
    rw [Function.comp_apply,hT]
    exact x.property.2
  have hs : fderiv ℂ (B ∘ T) 0 (0,1) ≠ 0 := by
    rw [fderiv_comp _ hb ht.differentiableAt,hT,ContinuousLinearMap.comp_apply,
      show fderiv ℂ T 0 = _ from
        ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ × ℂ)).add_const p).fderiv]
    exact h.simple p x.property
  have hw : contactW v 0 = 0 := by rw [he.eq_of_nhds,hb₀,mul_zero]
  have hc : ContinuousAt c x := continuousAt_subtype_val.sub continuousAt_const
  have hc₀ : c x = 0 := sub_self _
  refine ⟨c,v,hc,hc₀,hv,hw,?_,?_,?_⟩
  · change fderiv ℂ (contactW v) 0 (0,1) ≠ 0
    rw [he.fderiv_eq,fderiv_mul hg.differentiableAt (hb.comp 0 ht.differentiableAt)]
    simpa [show B (T 0) = 0 from hb₀] using mul_ne_zero hg₀ hs
  · exact nonzero_horizontal hn hw
  · have ht' : Tendsto c (𝓝 x) (𝓝 0) := hc₀ ▸ hc.tendsto
    filter_upwards [ht'.eventually he,ht'.eventually hr] with y hy hy'
    have hTy : T (c y) = y.val := sub_add_cancel _ _
    refine ⟨?_,?_,hy' ?_⟩
    · simp [c,p]
    · rw [hy,Function.comp_apply,hTy,show B y.val = 0 from y.property.2,mul_zero]
    · rw [show c y + p = y.val from hTy]
      exact y.property.1

omit h in
private theorem values_eq_range : contactValues F K =
    range (fun y : ↥(contactLocus F K) => y.val.1) := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property,rfl⟩

theorem arcs :
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ), (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧
      contactValues F K ⊆ ⋃ i, γ i '' Icc 0 1 := by
  letI : CompactSpace ↥(contactLocus F K) := isCompact_iff_compactSpace.mp h.compact_locus
  rw [values_eq_range]
  exact compact_contact_arcs _ h.real_contact

theorem thin : Thin (contactValues F K) := by
  letI : CompactSpace ↥(contactLocus F K) := isCompact_iff_compactSpace.mp h.compact_locus
  rw [values_eq_range]
  exact thin_contacts _ h.real_contact

end ContactGeometry
end Levi.ConePencil
