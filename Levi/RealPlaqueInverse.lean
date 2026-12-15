import Levi.RealPlaqueBase
import Levi.RealPlaqueLinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth change of coordinates preserving the transverse parameters

Apply the real inverse function theorem to the full ambient coordinates.
Shrink the resulting chart so that both maps are smooth everywhere in
their domains and the entire image stays in one affine chart.
-/
noncomputable section
namespace Levi.CP2.RealPlaquePatch
open Set Filter Topology
open scoped ContDiff

variable {K : Set P} {p : P} (S : RealPlaquePatch K p) (i : Fin 3) (l : D₂ →L[ℂ] ℂ)

structure Change where
  a : PartialHomeomorph X X
  src : 0 ∈ a.source
  center : a 0 = 0
  inside : ∀ y ∈ a.source, a y ∈ S.e.source ∧ S.e (a y) ∈ (chart i).source
  smooth : ∀ y ∈ a.source, ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ a.symm (a y)
  right : ∀ y ∈ a.source, S.project i l (a y) = y

private theorem nearby {g : X → X}
    (hs : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (hi : Function.Injective (fderiv ℝ g 0)) :
    ∀ᶠ q in 𝓝 0, ∃ D : X ≃L[ℝ] X, HasFDerivAt g (D : X →L[ℝ] X) q := by
  have hc : ContinuousAt (fderiv ℝ g) 0 :=
    (hs.self_of_nhds.fderiv_right (m := ∞) le_rfl).continuousAt
  have ho : IsOpen {L : X →L[ℝ] X | Function.Injective L} := ContinuousLinearMap.isOpen_injective
  filter_upwards [hs,hc.eventually (ho.eventually_mem hi)] with q hq hq'
  let F := (fderiv ℝ g q).toLinearMap
  have hin : Function.Injective F := hq'
  let D := LinearEquiv.ofBijective F ⟨hin,LinearMap.surjective_of_injective hin⟩
  exact ⟨D.toContinuousLinearEquiv,(hq.differentiableAt (by simp)).hasFDerivAt⟩

theorem change_exists (hi : S.e 0 ∈ (chart i).source) :
    ∃ l : D₂ →L[ℂ] ℂ, Nonempty (Change S i l) := by
  obtain ⟨l,hl⟩ := projection (S.invariant 0 0 S.src i hi) (S.immersion i hi)
  let g := S.project i l
  have h₀ : g 0 = 0 := by simp [g,project,S.center]
  have hu : ∀ᶠ q in 𝓝 (0:X), q ∈ S.e.source ∧ S.e q ∈ (chart i).source :=
    (S.e.open_source.eventually_mem S.src).and
      ((S.e.continuousAt S.src).eventually ((chart i).open_source.eventually_mem hi))
  have hs : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q :=
    hu.mono fun _ h => S.project_smooth i l h.1 h.2
  have hd := nearby hs (S.project_injective i l hi hl)
  obtain ⟨D,hD⟩ := hd.self_of_nhds
  let e := hs.self_of_nhds.toPartialHomeomorph g hD (by simp)
  have hsrc : (0:X) ∈ e.source := hs.self_of_nhds.mem_toPartialHomeomorph_source hD (by simp)
  have ht : (0:X) ∈ e.target := h₀ ▸ (show g 0 ∈ e.target from e.map_source hsrc)
  have he : e.symm 0 = 0 := by
    have h : e.symm (g 0) = 0 := e.left_inv hsrc
    rwa [h₀] at h
  have ht' : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [he] using (e.continuousAt_symm ht).tendsto
  obtain ⟨U,hU,hop,h0⟩ := eventually_nhds_iff.mp
    (ht'.eventually (hu.and (hs.and hd)))
  refine ⟨l,⟨⟨e.symm.restrOpen U hop,⟨ht,h0⟩,he,fun y hy => (hU y hy.2).1,?_,
    fun _ hy => e.right_inv hy.1⟩⟩⟩
  intro y hy
  obtain ⟨hs',D',hD'⟩ := (hU y hy.2).2
  exact ⟨e.contDiffAt_symm hy.1 hD' hs',hs'⟩

end Levi.CP2.RealPlaquePatch
