import Levi.BoxSmooth
import Levi.StraightProjective

/-!
# Tangency of a saturated hypersurface to the projective kernel

At each regular point the derivative of a real defining equation
annihilates the complex tangent to the plaque. No regularity of the
foliation at other points of the hypersurface is required.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set

variable {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {M : Set P}
    {i : Fin 3} {j : I} {z e : ℂ × ℂ} {r : ℂ × ℂ → ℝ}

open private rep_variation from Levi.StraightProjective

/-- The transverse coordinate sees precisely the affine conormal. -/
private theorem transverse_kernel (hB : Presents F B)
    (hj : (chart i).symm z ∈ (B.e j).source)
    (hk : F.A (rep i z) (i+1) * e.1 + F.A (rep i z) (i+2) * e.2 = 0) :
    (fderiv ℂ (B.e j ∘ (chart i).symm) z e).2 = 0 := by
  let A := B.e j ∘ (chart i).symm
  have hi := (chart i).map_target (show z ∈ (chart i).target by trivial)
  have ha : AnalyticAt ℂ A z := by
    have h := hB.forward_box_analytic hj hi
    rwa [(chart i).right_inv (show z ∈ (chart i).target by trivial)] at h
  let l (t : ℂ) := z + t • e
  have hl : HasDerivAt l e 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℂ)).smul_const e).const_add z
  have h₀ : l 0 = z := by simp [l]
  let γ := rep i ∘ l
  have hd : HasDerivAt γ (fderiv ℂ (rep i) z e) 0 := by
    have h := (rep_analytic i (l 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hl
    rwa [h₀] at h
  have hn : point (rep i z) ∈ (B.e j).source := by
    rw [point_eq (rep_ne _ _)]
    exact hj
  obtain ⟨c,_,hc⟩ := hB.differential j (rep i z) (rep_ne i z) hn
  have h := hc γ 0 _ (congrArg (rep i) h₀) hd
  rw [rep_variation,hk,mul_zero] at h
  have ht : HasDerivAt (fun t => (A (l t)).2) 0 0 := by
    apply h.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro t
    change (A (l t)).2 = B.t j (point (rep i (l t)))
    rw [point_eq (rep_ne _ _)]
    rfl
  have hA : HasFDerivAt A (fderiv ℂ A z) (l 0) := by
    rw [h₀]
    exact ha.differentiableAt.hasFDerivAt
  exact (hA.snd.comp_hasDerivAt 0 hl).unique ht

theorem defining_kernel (hB : Presents F B) (hM : B.atlas.Saturated M)
    (hr : DifferentiableAt ℝ r z)
    (he : ∀ᶠ y in 𝓝 z, (chart i).symm y ∈ M ↔ r y = 0)
    (hm : r z = 0) (hn : F.A (rep i z) ≠ 0)
    (hk : F.A (rep i z) (i+1) * e.1 + F.A (rep i z) (i+2) * e.2 = 0) :
    fderiv ℝ r z e = 0 := by
  have hp := he.self_of_nhds.mpr hm
  obtain ⟨j,hj⟩ := (hB.regular _ (rep_ne i z)).mpr hn
  change (chart i).symm z ∈ (B.e j).source at hj
  let A := B.e j ∘ (chart i).symm
  let E := chart i ∘ (B.e j).symm
  let a := A z
  have hz : z ∈ (chart i).target := by trivial
  have hi := (chart i).map_target hz
  have ha : AnalyticAt ℂ A z := by
    have h := hB.forward_box_analytic hj hi
    rwa [(chart i).right_inv hz] at h
  have hE : AnalyticAt ℂ E a := hB.hol.affine j hj i hi
  have hleft : (B.e j).symm a = (chart i).symm z := (B.e j).left_inv hj
  have hex : E a = z := (congrArg (chart i) hleft).trans ((chart i).right_inv hz)
  have ht : a ∈ (B.e j).target := (B.e j).map_source hj
  have hcomp : E ∘ A =ᶠ[𝓝 z] id := by
    filter_upwards [((chart i).continuousAt_symm hz).eventually
      ((B.e j).open_source.eventually_mem hj)] with y hy
    simp only [E,A,Function.comp_apply,(B.e j).left_inv hy,
      (chart i).right_inv (show y ∈ (chart i).target by trivial),id_eq]
  let H := r ∘ E
  have hd : DifferentiableAt ℝ H a :=
    (show DifferentiableAt ℝ r (E a) by rwa [hex]).comp a
      (hE.differentiableAt.restrictScalars ℝ)
  have hzero : ∀ᶠ w in 𝓝 a.1, H (w,a.2) = 0 := by
    have hw : Tendsto (fun w => (w,a.2)) (𝓝 a.1) (𝓝 a) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have he' := hE.continuousAt.eventually (show ∀ᶠ y in 𝓝 (E a),
      (chart i).symm y ∈ M ↔ r y = 0 by rwa [hex])
    have hi' : ∀ᶠ b in 𝓝 a, (B.e j).symm b ∈ (chart i).source :=
      ((B.e j).continuousAt_symm ht).eventually
        ((chart i).open_source.eventually_mem (show (B.e j).symm a ∈ _ by rwa [hleft]))
    filter_upwards [hw.eventually (he'.and (hi'.and
      ((B.e j).open_target.eventually_mem ht)))] with w hw'
    apply hw'.1.mp
    change (chart i).symm (chart i ((B.e j).symm (w,a.2))) ∈ M
    rw [(chart i).left_inv hw'.2.1]
    apply hM hp
    refine B.atlas.step_leaf ⟨j,hj,(B.e j).map_target hw'.2.2,?_⟩
    change a.2 = (B.e j ((B.e j).symm (w,a.2))).2
    rw [(B.e j).right_inv hw'.2.2]
  have hv (w : ℂ) : fderiv ℝ H a (w,0) = 0 := by
    have h : (fun w => H (w,a.2)) =ᶠ[𝓝 a.1] fun _ => 0 := hzero
    exact DFunLike.congr_fun ((hd.hasFDerivAt.comp a.1 ((hasFDerivAt_id (𝕜 := ℝ) a.1).prodMk
      (hasFDerivAt_const a.2 a.1))).fderiv.symm.trans
        ((h.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply _))) w
  have hback : H ∘ A =ᶠ[𝓝 z] r := hcomp.mono fun _ hy => congrArg r hy
  have hd' := (hd.hasFDerivAt.comp z
    (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hback.symm
  rw [hd'.fderiv]
  change fderiv ℝ H a (fderiv ℂ A z e) = 0
  have hk' : (fderiv ℂ A z e).2 = 0 := transverse_kernel hB hj hk
  exact (congrArg (fderiv ℝ H a) (show fderiv ℂ A z e = ((fderiv ℂ A z e).1,0) from
    Prod.ext rfl hk')).trans (hv _)

end Levi.ConePencil
