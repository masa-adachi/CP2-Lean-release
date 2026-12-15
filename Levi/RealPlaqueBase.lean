import Levi.LineGerm

/-!
# Real foliated charts with complex tangent planes

The real coordinates on each plaque need not preserve the complex
structure. In an affine chart we require only that the real differential
of the parametrization of the plaque have image stable under multiplication
by `I`. The ambient chart and its inverse are smooth over the reals.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology
open scoped ContDiff

structure RealPlaquePatch (K : Set P) (p : P) where
  e : PartialHomeomorph (ℂ × ℝ × ℝ) P
  src : 0 ∈ e.source
  center : e 0 = p
  smooth : ∀ y ∈ e.source, ∀ i, e y ∈ (chart i).source →
    ContDiffAt ℝ ∞ (chart i ∘ e) y ∧
    ContDiffAt ℝ ∞ (e.symm ∘ (chart i).symm) (chart i (e y))
  flat : ∀ y ∈ e.source, e y ∈ K ↔ y.2.2 = 0
  invariant : ∀ z s, (z,s,0) ∈ e.source → ∀ i, e (z,s,0) ∈ (chart i).source →
    ∀ v : ℂ, ∃ w : ℂ, fderiv ℝ (fun u : ℂ => chart i (e (u,s,0))) z w =
      Complex.I • fderiv ℝ (fun u : ℂ => chart i (e (u,s,0))) z v

structure RealPlaqueLeviFlat (K : Set P) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  patches : ∀ p ∈ K, Nonempty (RealPlaquePatch K p)

namespace RealPlaquePatch
abbrev X := ℂ × ℝ × ℝ
variable {K : Set P} {p : P} (S : RealPlaquePatch K p) (i : Fin 3)

def plaque (s : ℝ) (z : ℂ) := chart i (S.e (z,s,0))

theorem real_diff {z : ℂ} {s : ℝ} (hz : (z,s,0) ∈ S.e.source)
    (hi : S.e (z,s,0) ∈ (chart i).source) : DifferentiableAt ℝ (S.plaque i s) z :=
  ((S.smooth _ hz i hi).1.differentiableAt (by simp)).comp
    (f := fun w : ℂ => (w,s,(0:ℝ))) z (differentiableAt_id.prodMk (differentiableAt_const _))

theorem immersion (hi : S.e 0 ∈ (chart i).source) :
    Function.Injective (fderiv ℝ (S.plaque i 0) 0) := by
  let b := Prod.fst ∘ S.e.symm ∘ (chart i).symm
  have hd := S.real_diff i (z := 0) (s := 0) S.src hi
  have hb : DifferentiableAt ℝ b (S.plaque i 0 0) :=
    ((S.smooth 0 S.src i hi).2.differentiableAt (by simp)).fst
  have ht : Tendsto (fun z : ℂ => (z, (0:ℝ), (0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hinv : b ∘ S.plaque i 0 =ᶠ[𝓝 0] id := by
    filter_upwards [ht.eventually (S.e.open_source.eventually_mem S.src),
      ht.eventually ((S.e.continuousAt S.src).eventually ((chart i).open_source.eventually_mem hi))]
      with z hz hz'
    simp only [b,plaque,Function.comp_apply,(chart i).left_inv hz',S.e.left_inv hz]
    rfl
  have he := (hb.hasFDerivAt.comp 0 hd.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hinv)
  have hl : Function.LeftInverse (fderiv ℝ b (S.plaque i 0 0)) (fderiv ℝ (S.plaque i 0) 0) :=
    fun v => DFunLike.congr_fun he v
  exact hl.injective

/-- Replacing the first coordinate only preserves both transverse coordinates,
in particular the equation cutting out the hypersurface. -/
def project (l : D₂ →L[ℂ] ℂ) (q : X) : X :=
  (l (chart i (S.e q)) - l (chart i p),q.2)

variable (l : D₂ →L[ℂ] ℂ)

theorem project_smooth {q : X} (hq : q ∈ S.e.source) (hi : S.e q ∈ (chart i).source) :
    ContDiffAt ℝ ∞ (S.project i l) q :=
  (((l.restrictScalars ℝ).contDiff.contDiffAt.comp q (S.smooth _ hq i hi).1).sub
    contDiffAt_const).prodMk contDiffAt_snd

theorem project_injective (hi : S.e 0 ∈ (chart i).source)
    (hl : Function.Injective (fun z => l (fderiv ℝ (S.plaque i 0) 0 z))) :
    Function.Injective (fderiv ℝ (S.project i l) 0) := by
  let F := fderiv ℝ (S.project i l) 0
  have hd : HasFDerivAt (S.project i l) F 0 :=
    ((S.project_smooth i l S.src hi).differentiableAt (by simp)).hasFDerivAt
  have h₂ (v : X) : (F v).2 = v.2 :=
    DFunLike.congr_fun (hd.snd.unique hasFDerivAt_snd) v
  have h₁ (v : ℂ) : (F (v,0)).1 = l (fderiv ℝ (S.plaque i 0) 0 v) := by
    have ha := (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).prodMk (hasFDerivAt_const (0 : ℝ × ℝ) 0)
    have hb := ((l.restrictScalars ℝ).hasFDerivAt.comp 0
      (S.real_diff i (z := 0) (s := 0) S.src hi).hasFDerivAt).sub_const (l (chart i p))
    exact DFunLike.congr_fun ((hd.fst.comp (f := fun w : ℂ => (w, (0:ℝ × ℝ))) (0:ℂ) ha).unique hb) v
  intro u v huv
  have he : F (u-v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
  apply sub_eq_zero.mp
  have ht : (u-v).2 = 0 := (h₂ _).symm.trans (congrArg Prod.snd he)
  refine Prod.ext (hl ?_) ht
  exact (h₁ _).symm.trans ((congrArg Prod.fst ((congrArg F (show ((u-v).1,0) = u-v from Prod.ext rfl ht.symm)).trans
    (he.trans (map_zero F).symm))).trans (h₁ _))

end RealPlaquePatch
end Levi.CP2
