import Levi.BundleDefs

/-!
# Agreement of the intrinsic leaf covectors on overlapping boxes

The background frame logarithms differ by a function of the transverse
coordinate. Subtracting a transverse Poincaré logarithm in each box
preserves this property. Differentiation along a plaque therefore
produces the very same covector for either choice of box.
-/

noncomputable section
namespace Levi.CP2.Bundle
open Set Filter Topology Levi.FlowBox
open scoped ContDiff Manifold

variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I} {i l : I} {x : P}

theorem leaf_of_shift (h : Presents F B)
    (hi : x ∈ (B.e i).source) (hl : x ∈ (B.e l).source)
    {f g : P → ℝ} (hf : SmoothScalarAt f x) (hg : SmoothScalarAt g x)
    {c : ℝ} (he : ∀ᶠ y in 𝓝 x, B.t i y = B.t i x → f y = g y + c) (w : ℂ) :
    fderiv ℝ (f ∘ (B.e i).symm) (B.e i x) (w,0) =
      fderiv ℝ (g ∘ (B.e l).symm) (B.e l x)
        (fderiv ℂ (change B l i) (B.e i x) (w,0)) := by
  let v : PlanePair := (w,0)
  let γ (s : ℝ) := B.e i x + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (B.e i x)
  have hz : B.e i x = γ 0 := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 (B.e i x)) := by rw [hz]; exact hγ.continuousAt.tendsto
  have hs := ((B.e i).continuousAt_symm ((B.e i).map_source hi)).tendsto
  rw [(B.e i).left_inv hi] at hs
  have hm := hs.comp ht
  have hd : AnalyticAt ℂ (change B l i) (B.e i x) := B.hol i l x hi hl
  have hδ := (hd.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hγ hz
  have hδ₀ : B.e l x = (change B l i ∘ γ) 0 := by
    rw [Function.comp_apply,← hz,change,Function.comp_apply,(B.e i).left_inv hi]
  have hf' : DifferentiableAt ℝ (f ∘ (B.e i).symm) (B.e i x) :=
    (h.weight_pull_box hi hf).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (g ∘ (B.e l).symm) (B.e l x) :=
    (h.weight_pull_box hl hg).differentiableAt (by simp)
  have h₁ := hf'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hz
  have h₂ := (hg'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hδ hδ₀).add_const c
  apply h₁.unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards [hm.eventually he, hm.eventually ((B.e l).open_source.eventually_mem hl),
    ht.eventually ((B.e i).open_target.eventually_mem ((B.e i).map_source hi))] with s he' hl' hs'
  change f ((B.e i).symm (γ s)) =
    g ((B.e l).symm (B.e l ((B.e i).symm (γ s)))) + c
  change (B.e i).symm (γ s) ∈ (B.e l).source at hl'
  rw [(B.e l).left_inv hl']
  apply he'
  change (B.e i ((B.e i).symm (γ s))).2 = (B.e i x).2
  rw [(B.e i).right_inv hs']
  simp [γ,v]

theorem local_shift {Δ : Operator} (D : Background B Δ)
    (hi : x ∈ (B.e i).source) (hl : x ∈ (B.e l).source) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, B.t i y = B.t i x →
      B.t l y = B.t l x ∧ D.b i y = D.b l y + c := by
  obtain ⟨φ,hφ,he⟩ := B.firstIntegral i l x hi hl
  change AnalyticAt ℂ φ (B.t i x) at hφ
  change ∀ᶠ y in 𝓝 x, B.t l y = φ (B.t i y) at he
  exact ⟨Real.log ‖deriv φ (B.t i x)‖,by
    filter_upwards [(B.e i).open_source.eventually_mem hi,
      (B.e l).open_source.eventually_mem hl,eventually_eventually_nhds.mpr he] with y hi' hl' he' hy
    have hφ' : AnalyticAt ℂ φ (B.t i y) := by rwa [hy]
    exact ⟨by rw [he'.self_of_nhds,he.self_of_nhds,hy],
      by rw [D.change i l y hi' hl' φ hφ' he',hy]⟩⟩

theorem background_agree (h : Presents F B)
    (hi : x ∈ (B.e i).source) (hl : x ∈ (B.e l).source) :
    let q := fun r => (ConeMetric.background h).b r ∘ (B.e r).symm
    ∀ w : ℂ, fderiv ℝ (q i) (B.e i x) (w,0) =
      fderiv ℝ (q l) (B.e l x) (fderiv ℂ (change B l i) (B.e i x) (w,0)) := by
  let D := ConeMetric.background h
  obtain ⟨c,hc⟩ := local_shift D hi hl
  exact leaf_of_shift h hi hl (D.smooth_b i x hi) (D.smooth_b l x hl)
    (c := c) (hc.mono fun _ hy ht => (hy ht).2)

theorem leaf_agree {I : Type} {d : ℕ} {F : Form d} {B : Boxes P I} {i l : I}
    {x : P} {K : Set P} {u : P → ℝ}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (h : Presents F B) (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (ConeMetric.initial h hk A) ConeMetric.lap ConeMetric.grad u)
    (hi : x ∈ (B.e i).source) (hl : x ∈ (B.e l).source) (hx : x ∈ Kᶜ) :
    let q := ConeMetric.plaques h K j χ u
    ∀ w : ℂ, fderiv ℝ (q i) (B.e i x) (w,0) =
      fderiv ℝ (q l) (B.e l x) (fderiv ℂ (change B l i) (B.e i x) (w,0)) := by
  let D := ConeMetric.background h
  obtain ⟨c,hc⟩ := local_shift D hi hl
  refine leaf_of_shift h hi hl
    (D.smooth_corrected_error h hk (disk_lifting hk) A hu hi hx)
    (D.smooth_corrected_error h hk (disk_lifting hk) A hu hl hx)
    (c := c + Real.log (boxDensity B K l x) - Real.log (boxDensity B K i x)) ?_
  filter_upwards [hc] with y hy ht
  obtain ⟨ht',hb⟩ := hy ht
  dsimp only [D] at hb
  simp only [Pi.add_apply,Background.localError,Background.errorLog,boxDensity,hb,ht,ht']
  ring

end Levi.CP2.Bundle
