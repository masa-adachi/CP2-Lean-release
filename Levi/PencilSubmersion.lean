import Levi.PencilSubmersionBase
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The scalar holomorphic model of a Levi-flat hypersurface

In any one affine chart around each point a single holomorphic
submersion with real level set M suffices. Completing its differential
by a coordinate projection produces full holomorphic flattenings. In
the opposite direction the first coordinate of the flattening already
provides the required scalar.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {M : Set P} {p : P} {i : Fin 3} {f : ℂ × ℂ → ℂ}

namespace SubmersionLeviFlat

private theorem coordinate {L : ℂ × ℂ →L[ℂ] ℂ} (hn : L ≠ 0) :
    ∃ K : ℂ × ℂ →L[ℂ] ℂ, ∀ v, L v = 0 → K v = 0 → v = 0 := by
  by_cases h : L (0,1) = 0
  · have h' : L (1,0) ≠ 0 := by
      intro hz
      apply hn
      apply ContinuousLinearMap.ext
      intro v
      have he : v.1 • ((1,0):ℂ × ℂ) + v.2 • ((0,1):ℂ × ℂ) = v := by simp
      rw [← he,map_add,map_smul,map_smul,h,hz]
      simp
    refine ⟨ContinuousLinearMap.snd ℂ ℂ ℂ,fun v hv hs => ?_⟩
    change v.2 = 0 at hs
    have he : v.1 • ((1,0):ℂ × ℂ) = v := by apply Prod.ext <;> simp [hs]
    rw [← he,map_smul,smul_eq_mul] at hv
    exact Prod.ext ((mul_eq_zero.mp hv).resolve_right h') hs
  · refine ⟨ContinuousLinearMap.fst ℂ ℂ ℂ,fun v hv hs => ?_⟩
    change v.1 = 0 at hs
    have he : v.2 • ((0,1):ℂ × ℂ) = v := by apply Prod.ext <;> simp [hs]
    rw [← he,map_smul,smul_eq_mul] at hv
    exact Prod.ext hs ((mul_eq_zero.mp hv).resolve_right h)

private theorem inverse {q : ℂ × ℂ} (hf : AnalyticAt ℂ f q) (hn : fderiv ℂ f q ≠ 0) :
    ∃ E : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), q ∈ E.source ∧ E q = 0 ∧
      (∀ y, (E y).1 = f y - f q) ∧ AnalyticAt ℂ (⇑E) q ∧ AnalyticAt ℂ (⇑E.symm) 0 := by
  obtain ⟨K,hK⟩ := coordinate hn
  let G := fun y => (f y - f q,K y - K q)
  have hg : AnalyticAt ℂ G q :=
    (hf.sub analyticAt_const).prod ((K.analyticAt _).sub analyticAt_const)
  have h₀ : G q = 0 := by simp [G]
  have hd : HasFDerivAt G ((fderiv ℂ f q).prod K) q :=
    (hf.differentiableAt.hasFDerivAt.sub_const _).prodMk (K.hasFDerivAt.sub_const _)
  have hi : Function.Injective (fderiv ℂ G q).toLinearMap := by
    intro x y he
    have hz : fderiv ℂ G q (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    rw [hd.fderiv] at hz
    exact sub_eq_zero.mp (hK _ (congrArg Prod.fst hz) (congrArg Prod.snd hz))
  let A := (LinearEquiv.ofBijective (fderiv ℂ G q).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt G (A : ℂ × ℂ →L[ℂ] ℂ × ℂ) q := hg.hasStrictFDerivAt
  let E := hs.toPartialHomeomorph G
  have hp : q ∈ E.source := hs.mem_toPartialHomeomorph_source
  refine ⟨E,hp,h₀,fun _ => rfl,hg,?_⟩
  rw [← h₀]
  exact E.analyticAt_symm' (i := A) hp hg rfl

private theorem patch (hp : p ∈ M) (hi : p ∈ (chart i).source)
    (hf : AnalyticAt ℂ f (chart i p)) (hn : fderiv ℂ f (chart i p) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (chart i p), (chart i).symm z ∈ M ↔ (f z).im = 0) :
    Nonempty (AnalyticPatch M p) := by
  obtain ⟨E,hq,h₀,hf',hE,hE'⟩ := inverse hf hn
  have hr : (f (chart i p)).im = 0 := he.self_of_nhds.mp (by rwa [(chart i).left_inv hi])
  have ht : (0:ℂ × ℂ) ∈ E.target := h₀ ▸ E.map_source hq
  have hs : E.symm 0 = chart i p := by rw [← h₀,E.left_inv hq]
  have hlim : Tendsto E.symm (𝓝 0) (𝓝 (chart i p)) := hs ▸ hE'.continuousAt.tendsto
  have H := hE'.eventually_analyticAt.and (hlim.eventually
    (hE.eventually_analyticAt.and he))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp H
  let A := (E.symm.trans (chart i).symm).restrOpen U ho
  refine ⟨⟨A,⟨⟨ht,mem_univ _⟩,hu⟩,?_,?_,?_⟩⟩
  · change (chart i).symm (E.symm 0) = p
    rw [hs,(chart i).left_inv hi]
  · intro a ha
    change (chart i).symm (E.symm a) ∈ M ↔ _
    rw [(hU ha.2).2.2,← E.right_inv ha.1.1,hf',Complex.sub_im,hr,sub_zero,E.right_inv ha.1.1]
  · intro a ha j hj
    have hx : A a ∈ (chart i).source := (chart i).map_target (mem_univ _)
    have he' : chart i (A a) = E.symm a := (chart i).right_inv (mem_univ _)
    have ht := chart_transition i j _ hx hj
    rw [he'] at ht
    have h' : AnalyticAt ℂ (⇑E) (chart i (A a)) := by
      rw [he']
      exact (hU ha.2).2.1
    exact ⟨ht.comp (hU ha.2).1,h'.comp_of_eq (chart_transition j i _ hj hx)
      (by rw [(chart j).left_inv hj]; rfl)⟩

theorem analytic (h : SubmersionLeviFlat M) : AnalyticLeviFlat M := by
  refine ⟨h.nonempty,h.compact,?_⟩
  intro p hp
  obtain ⟨i,hi,_,hf,hn,he⟩ := h.local_model p hp
  exact patch hp hi hf hn he

end SubmersionLeviFlat


theorem AnalyticLeviFlat.submersion (h : AnalyticLeviFlat M) : SubmersionLeviFlat M := by
  refine ⟨h.nonempty,h.compact,?_⟩
  intro p hp
  obtain ⟨A⟩ := h.patches p hp
  obtain ⟨i,hi⟩ := chart_cover p
  let G := chart i ∘ A.e
  let B := A.e.symm ∘ (chart i).symm
  let f := Prod.fst ∘ B
  have h₀ : G 0 = chart i p := by simp only [G,Function.comp_apply,A.center]
  have h₁ : A.e 0 ∈ (chart i).source := by rwa [A.center]
  have hG : AnalyticAt ℂ G 0 := (A.hol _ A.src i h₁).1
  have hB : AnalyticAt ℂ B (G 0) := (A.hol _ A.src i h₁).2
  have hf : AnalyticAt ℂ f (G 0) := analyticAt_fst.comp hB
  have he : f ∘ G =ᶠ[𝓝 0] Prod.fst := by
    filter_upwards [A.e.open_source.eventually_mem A.src,(A.e.continuousAt A.src).eventually
      ((chart i).open_source.eventually_mem h₁)] with a ha ha'
    simp only [f,B,G,Function.comp_apply,(chart i).left_inv ha',A.e.left_inv ha]
  refine ⟨i,hi,f,h₀ ▸ hf,?_,?_⟩
  · rw [← h₀]
    intro hn
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ hf.differentiableAt hG.differentiableAt,hn,
      (hasFDerivAt_fst (𝕜 := ℂ) (p := (0:ℂ × ℂ))).fderiv] at hd
    exact zero_ne_one (DFunLike.congr_fun hd ((1,0):ℂ × ℂ) : (0:ℂ) = 1)
  · have ht : p ∈ A.e.target := by simpa only [A.center] using A.e.map_source A.src
    have ho := (chart i).continuousAt_symm ((chart i).map_source hi)
    have hr : (chart i).symm (chart i p) ∈ A.e.target := by rwa [(chart i).left_inv hi]
    filter_upwards [ho.eventually (A.e.open_target.eventually_mem hr)] with z hz
    have hh := A.flat _ (A.e.map_target hz)
    rw [A.e.right_inv hz] at hh
    exact hh

theorem submersion_iff_analytic : SubmersionLeviFlat M ↔ AnalyticLeviFlat M :=
  ⟨SubmersionLeviFlat.analytic,AnalyticLeviFlat.submersion⟩

end Levi.ConePencil
