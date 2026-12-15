import Levi.PlaqueGraph

/-!
# Choosing a horizontal direction in a smooth Levi-flat patch

A nontrivial horizontal affine coordinate exists at every embedded
plaque. The coordinates chosen here are translations and permutations of
the standard affine coordinates. No projective normalizations at other
centers are asserted.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets
open scoped ContDiff
namespace Param

def embed (q : X) : ℂ × ℝ × ℝ := (q.1,q.2,0)

theorem embed_smooth : ContDiff ℝ ∞ embed :=
  contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)

def centered (T : D₂ ≃L[ℂ] D₂) (v : D₂) : D₂ ≃ₜ D₂ :=
  T.toHomeomorph.trans (Homeomorph.subRight (T v))

theorem centered_apply (T : D₂ ≃L[ℂ] D₂) (v z : D₂) : centered T v z = T z - T v := rfl

theorem centered_hol (T : D₂ ≃L[ℂ] D₂) (v : D₂) :
    Differentiable ℂ (centered T v) := T.differentiable.sub_const _

theorem centered_inv (T : D₂ ≃L[ℂ] D₂) (v : D₂) :
    Differentiable ℂ (centered T v).symm := by
  have h : Differentiable ℂ (fun z => z + T v) := differentiable_id.add_const _
  exact T.symm.differentiable.comp h

theorem centered_smooth (T : D₂ ≃L[ℂ] D₂) (v : D₂) :
    ContDiff ℝ ∞ (centered T v) :=
  ((T.contDiff (n := ∞)).restrict_scalars ℝ).sub contDiff_const

end Param
open Param
variable {K : Set P} {p : P}

namespace SmoothPatch
variable (S : SmoothPatch K p) (i : Fin 3)

theorem affine_immersion (hi : p ∈ (chart i).source) :
    deriv (chart i ∘ S.slice) 0 ≠ 0 := by
  let a := chart i ∘ S.slice
  let b := Prod.fst ∘ S.e.symm ∘ (chart i).symm
  have ha : DifferentiableAt ℂ a 0 := (S.slice_analytic i hi).differentiableAt
  have h₀ : S.e 0 ∈ (chart i).source := by rwa [S.center]
  have hb : DifferentiableAt ℝ b (a 0) :=
    ((S.smooth 0 S.src i h₀).2.differentiableAt (by simp)).fst
  have hinv : b ∘ a =ᶠ[𝓝 0] id := by
    have hi' := S.slice_cont.self_of_nhds.preimage_mem_nhds
      ((chart i).open_source.mem_nhds (show S.slice 0 ∈ _ from h₀))
    filter_upwards [S.in_source,hi'] with z hz hz'
    simp only [b,a,Function.comp_apply,(chart i).left_inv (show S.slice z ∈ _ from hz')]
    exact congrArg Prod.fst (S.e.left_inv hz)
  have he := (hb.hasFDerivAt.comp 0 (ha.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hinv)
  have h1 : fderiv ℝ b (a 0) ((1 : ℂ) • deriv a 0) = 1 := DFunLike.congr_fun he 1
  intro hz
  change deriv a 0 = 0 at hz
  simp only [hz,smul_zero,map_zero,zero_ne_one] at h1

def position (T : D₂ ≃L[ℂ] D₂) (q : X) := centered T (chart i p) (chart i (S.e (embed q)))

theorem choose_axis (hi : p ∈ (chart i).source) :
    ∃ T : D₂ ≃L[ℂ] D₂, horizontal (fun q => (S.position i T q).1) 0 ≠ 0 := by
  let a := chart i ∘ S.slice
  have ha : DifferentiableAt ℂ a 0 := (S.slice_analytic i hi).differentiableAt
  have hh : deriv (fun z => (a z).1) 0 ≠ 0 ∨ deriv (fun z => (a z).2) 0 ≠ 0 := by
    by_contra! hn
    have he : HasDerivAt a (0,0) 0 := by
      have h := ha.fst.hasDerivAt.prodMk ha.snd.hasDerivAt
      rw [hn.1,hn.2] at h
      exact h
    exact S.affine_immersion i hi he.deriv
  rcases hh with h|h
  · refine ⟨ContinuousLinearEquiv.refl ℂ D₂,?_⟩
    exact (ha.fst.hasDerivAt.sub_const (chart i p).1).deriv.trans_ne h
  · refine ⟨ContinuousLinearEquiv.prodComm ℂ ℂ ℂ,?_⟩
    exact (ha.snd.hasDerivAt.sub_const (chart i p).2).deriv.trans_ne h

def parameter (T : D₂ ≃L[ℂ] D₂) (z : D₂) :=
  (S.e.symm ((chart i).symm ((centered T (chart i p)).symm z))).2.1

theorem chart_domain (hi : p ∈ (chart i).source) :
    ∀ᶠ q in 𝓝 (0 : X), embed q ∈ S.e.source ∧ S.e (embed q) ∈ (chart i).source := by
  have ht : Tendsto embed (𝓝 0) (𝓝 0) := embed_smooth.continuous.continuousAt.tendsto
  have h₁ : ∀ᶠ z in 𝓝 0, z ∈ S.e.source := S.e.open_source.mem_nhds S.src
  have h₂ : ∀ᶠ z in 𝓝 0, S.e z ∈ (chart i).source :=
    (S.e.continuousAt S.src).preimage_mem_nhds ((chart i).open_source.mem_nhds
      (by rwa [S.center]))
  exact ht.eventually (h₁.and h₂)

theorem affine_graph (hi : p ∈ (chart i).source) (T : D₂ ≃L[ℂ] D₂)
    (hn : horizontal (fun q => (S.position i T q).1) 0 ≠ 0) :
    Nonempty (PlaqueGraph (fun q => (S.position i T q).1)
      (fun q => (S.position i T q).2) (S.parameter i T)) := by
  have h₀ : S.position i T 0 = 0 := by
    change T (chart i (S.e 0)) - T (chart i p) = 0
    rw [S.center,sub_self]
  refine has_graph (congrArg Prod.fst h₀) (congrArg Prod.snd h₀) ?_ ?_ hn ?_
  · filter_upwards [S.chart_domain i hi] with q h
    have hd := ((S.smooth _ h.1 i h.2).1.comp q embed_smooth.contDiffAt)
    have hv : ContDiffAt ℝ ∞ (S.position i T) q :=
      (centered_smooth T _).contDiffAt.comp q hd
    exact ⟨hv.fst,hv.snd⟩
  · filter_upwards [S.chart_domain i hi] with q h
    have hd := (S.hol q.1 q.2 h.1 i h.2).differentiableAt
    have hv : DifferentiableAt ℂ (fun z => S.position i T (z,q.2)) q.1 :=
      (centered_hol T _ _).comp _ hd
    exact ⟨hv.fst,hv.snd⟩
  · filter_upwards [S.chart_domain i hi] with q h
    change DifferentiableAt ℝ (S.parameter i T) (S.position i T q) ∧
      S.parameter i T (S.position i T q) = q.2
    have he : (centered T (chart i p)).symm (S.position i T q) = chart i (S.e (embed q)) :=
      (centered T (chart i p)).symm_apply_apply _
    constructor
    · have hd : DifferentiableAt ℝ (S.e.symm ∘ (chart i).symm)
          ((centered T (chart i p)).symm (S.position i T q)) := by
        rw [he]
        exact (S.smooth _ h.1 i h.2).2.differentiableAt (by simp)
      exact (hd.comp _ ((centered_inv T (chart i p) _).restrictScalars ℝ)).snd.fst
    · rw [parameter,he,(chart i).left_inv h.2,S.e.left_inv h.1]
      rfl

end SmoothPatch
end Levi.CP2
