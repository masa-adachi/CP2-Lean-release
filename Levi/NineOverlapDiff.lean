import Levi.LineGerm

/-!
# Tangent vectors under changes of graph chart

A holomorphic disc lying in a real graph has tangent in the complex
plaque direction. We prove this by taking the real derivatives of its
height in the directions 1 and i. The transverse contribution is a
real multiple of one fixed complex number in both equations.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
open scoped ContDiff

private theorem transverse_vanish {a b c d : ℂ} {r s : ℝ}
    (h : b = a * c + (r : ℂ) * d)
    (hi : Complex.I * b = (Complex.I * a) * c + (s : ℂ) * d) :
    b = a * c := by
  have h0 : ((Complex.I * (r : ℂ)) - (s : ℂ)) * d = 0 := by
    linear_combination hi - Complex.I * h
  rcases mul_eq_zero.mp h0 with he | he
  · have hr : r = 0 := by simpa using congrArg Complex.im he
    simpa [hr] using h
  · simpa [he] using h

theorem disc_tangent {f : ℂ × ℝ → ℂ} {a b : ℝ} (F : Graph f a b)
    {u : ℂ → D₂} {v : D₂} {s : ℂ → ℝ} {z : ℂ}
    (hd : HasDerivAt u v z) (hs : DifferentiableAt ℝ s z)
    (hp : ((u z).1,s z) ∈ graphBox a b)
    (he : ∀ᶠ y in 𝓝 z, (u y).2 = f ((u y).1,s y)) :
    v.2 = v.1 * graphSlope f ((u z).1,s z) := by
  let p := ((u z).1,s z)
  let D := fderiv ℝ f p
  let T := fderiv ℝ s z
  have hf : DifferentiableAt ℝ f p :=
    (F.smooth.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hc := (F.hol p.2 hp.2).differentiableAt (isOpen_ball.mem_nhds hp.1)
  have hz : ∀ w : ℂ, D (w,0) = w * graphSlope f p := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have e := (hf.hasFDerivAt.comp p.1 h).unique (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    exact fun w => DFunLike.congr_fun e w
  have hR := hd.hasFDerivAt.restrictScalars ℝ
  have hid := hR.snd.unique ((hf.hasFDerivAt.comp z
    (hR.fst.prodMk hs.hasFDerivAt)).congr_of_eventuallyEq he)
  have h (w : ℂ) : w * v.2 = (w * v.1) * graphSlope f p + (T w : ℂ) * D (0,1) := by
    have hw : w * v.2 = D (w * v.1,T w) := DFunLike.congr_fun hid w
    rw [hw,show (w * v.1,T w) = (w * v.1,(0:ℝ)) + (T w) • ((0,1) : ℂ × ℝ)
      from by simp, map_add,hz,map_smul,Complex.real_smul]
  exact transverse_vanish (by simpa only [one_mul] using h 1) (h Complex.I)

variable {K : Set P} {p q : P} {A : GraphView K p} {B : GraphView K q} {x : D₂}

theorem transition_diff (ha : x ∈ A.e.target) (hb : A.e.symm x ∈ B.e.source) :
    DifferentiableAt ℂ (B.e ∘ A.e.symm) x := by
  obtain ⟨i,hi⟩ := chart_cover (A.e.symm x)
  apply ((B.forward _ hb i hi).comp x (A.inv _ ha i hi)).congr_of_eventuallyEq
  filter_upwards [(A.e.continuousAt_symm ha).preimage_mem_nhds
    ((chart i).open_source.mem_nhds hi)] with y hy
  simp only [Function.comp_apply,(chart i).left_inv (show A.e.symm y ∈ _ from hy)]

theorem transition_left (ha : x ∈ A.e.target) (hb : A.e.symm x ∈ B.e.source) (v : D₂) :
    fderiv ℂ (A.e ∘ B.e.symm) (B.e (A.e.symm x)) (fderiv ℂ (B.e ∘ A.e.symm) x v) = v := by
  have h' : B.e.symm (B.e (A.e.symm x)) ∈ A.e.source := by
    rw [B.e.left_inv hb]
    exact A.e.map_target ha
  have eq : ((A.e ∘ B.e.symm) ∘ (B.e ∘ A.e.symm)) =ᶠ[𝓝 x] id := by
    filter_upwards [A.e.open_target.mem_nhds ha,(A.e.continuousAt_symm ha).preimage_mem_nhds
      (B.e.open_source.mem_nhds hb)] with y hy hy'
    simp only [Function.comp_apply,B.e.left_inv (show A.e.symm y ∈ _ from hy'),A.e.right_inv hy,id_eq]
  have h := (transition_diff (B.e.map_source hb) h').hasFDerivAt.comp x
    (transition_diff ha hb).hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq eq)) v

end Levi.CP2.Nine
