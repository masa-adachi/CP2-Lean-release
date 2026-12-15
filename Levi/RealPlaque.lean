import Levi.RealPlaqueInverse

/-!
# Holomorphic plaque parameters from complex tangent planes

An affine projection is a local coordinate along a real plaque. In that
coordinate the differential on the projected coordinate is the identity.
Invariance of the tangent plane then gives complex differentiability of
the whole parametrization. Holomorphy is preserved by changes of affine
chart.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology
open scoped ContDiff

variable {K : Set P} {p : P}

namespace RealPlaquePatch
namespace Change
variable {S : RealPlaquePatch K p} {i : Fin 3} {l : D₂ →L[ℂ] ℂ}
  (A : Change S i l) {z : ℂ} {s : ℝ}

theorem transverse {y : X} (hy : y ∈ A.a.source) : (A.a y).2 = y.2 :=
  by have h := congrArg Prod.snd (A.right y hy); exact h

theorem normalized {y : X} (hy : y ∈ A.a.source) :
    l (chart i (S.e (A.a y))) - l (chart i p) = y.1 :=
  congrArg Prod.fst (A.right y hy)

def curve (s : ℝ) (u : ℂ) := S.e (A.a (u,s,0))

theorem near (hz : (z,s,0) ∈ A.a.source) :
    ∀ᶠ w in 𝓝 z, (w,s,0) ∈ A.a.source :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (A.a.open_source.mem_nhds hz)

theorem complex_diff (hz : (z,s,0) ∈ A.a.source) :
    DifferentiableAt ℂ (chart i ∘ A.curve s) z := by
  let b := fun w : ℂ => (A.a (w,s,0)).1
  have hb : DifferentiableAt ℝ b z :=
    (((A.smooth _ hz).1.differentiableAt (by simp)).comp (f := fun w : ℂ => (w,s,(0:ℝ))) z
      (differentiableAt_id.prodMk (differentiableAt_const _))).fst
  have he (w : ℂ) (hw : (w,s,0) ∈ A.a.source) :
      A.a (w,s,0) = (b w,s,0) := Prod.ext rfl (A.transverse hw)
  obtain ⟨hsrc,hi⟩ := A.inside _ hz
  rw [he z hz] at hsrc hi
  have h := (S.real_diff i hsrc hi).hasFDerivAt.comp z hb.hasFDerivAt
  have h' : (chart i ∘ A.curve s) =ᶠ[𝓝 z] S.plaque i s ∘ b := by
    filter_upwards [A.near hz] with w hw
    simp only [Function.comp_apply,curve,he w hw,plaque]
  have hd := h.congr_of_eventuallyEq h'
  apply diff l (S.invariant (b z) s hsrc i hi) hd
  have hd' := ((l.restrictScalars ℝ).hasFDerivAt.comp z hd).sub_const (l (chart i p))
  have hn := hd'.unique ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq
    ((A.near hz).mono fun _ hw => A.normalized hw))
  exact fun v => DFunLike.congr_fun hn v

theorem analytic (hz : (z,s,0) ∈ A.a.source) (j : Fin 3)
    (hj : A.curve s z ∈ (chart j).source) : AnalyticAt ℂ (chart j ∘ A.curve s) z := by
  obtain ⟨U,hU,ho,h₀⟩ := eventually_nhds_iff.mp (A.near hz)
  have ha : AnalyticAt ℂ (chart i ∘ A.curve s) z :=
    DifferentiableOn.analyticAt (fun w hw => (A.complex_diff (hU w hw)).differentiableWithinAt)
      (ho.mem_nhds h₀)
  have hi : A.curve s z ∈ (chart i).source := (A.inside _ hz).2
  apply ((chart_transition i j _ hi hj).comp (f := chart i ∘ A.curve s) ha).congr
  filter_upwards [A.near hz] with w hw
  exact congrArg (chart j) ((chart i).left_inv (A.inside _ hw).2)

def toPatch : SmoothPatch K p where
  e := A.a.trans S.e
  src := ⟨A.src,(A.inside _ A.src).1⟩
  center := (congrArg S.e A.center).trans S.center
  smooth := by
    intro y hy j hj
    obtain ⟨hf,hb⟩ := S.smooth (A.a y) hy.2 j hj
    refine ⟨hf.comp y (A.smooth _ hy.1).1,?_⟩
    have h : ContDiffAt ℝ ∞ A.a.symm
        ((S.e.symm ∘ (chart j).symm) (chart j (S.e (A.a y)))) := by
      simp only [Function.comp_apply,(chart j).left_inv (show S.e (A.a y) ∈ _ from hj),
        S.e.left_inv (show A.a y ∈ _ from hy.2)]
      exact (A.smooth _ hy.1).2
    exact h.comp _ hb
  flat := by
    intro y hy
    change S.e (A.a y) ∈ K ↔ _
    rw [S.flat (A.a y) hy.2,A.transverse hy.1]
  hol := fun _ _ hz j hj => A.analytic hz.1 j hj

end Change

theorem toSmooth (S : RealPlaquePatch K p) : Nonempty (SmoothPatch K p) := by
  obtain ⟨i,hi⟩ := chart_cover (S.e 0)
  obtain ⟨l,⟨A⟩⟩ := S.change_exists i hi
  exact ⟨A.toPatch⟩

end RealPlaquePatch

theorem RealPlaqueLeviFlat.toSmooth (h : RealPlaqueLeviFlat K) : SmoothLeviFlat K :=
  ⟨h.nonempty,h.compact,fun p hp => (h.patches p hp).elim RealPlaquePatch.toSmooth⟩

end Levi.CP2
