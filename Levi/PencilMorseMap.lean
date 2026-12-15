import Levi.PencilMorseFrame

/-!
# Inverse coordinates and the exact frame at a real contact

The fiber coordinate W and the unit g are obtained from a single
holomorphic first integral. Differentiating its Morse expression gives
both components of the chart transition, also at the branch point.
-/

noncomputable section
namespace Levi.ConePencil.MorseChart
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {M : Set P} {z c : ℂ}
variable (D : MorseChart F M z c)

def q (t : ℂ) := D.A.q (t-z)
def W (p : ℂ × ℂ) := (D.A.e.symm (p-(z,0))).2 + c
def X (p : ℂ × ℂ) := (D.A.e (p-(z,c))).2
def Y (p : ℂ × ℂ) := (p.1,D.W p)
def Z (p : ℂ × ℂ) := (p.1,D.X p)
def V (p : ℂ × ℂ) := D.q p.1 + p.2^2
def g (p : ℂ × ℂ) := D.I.g (D.Y p)
def u (U : ℂ × ℂ → ℝ) (t s : ℂ) := U (D.Y (t,s)) - Real.log ‖D.g (t,s)‖

theorem q_zero : D.q z = 0 := by simp [q,D.A.q_zero,D.I.centered]
theorem W_zero : D.W (z,0) = c := by simp [W,D.A.inverse_zero]
theorem X_zero : D.X (z,c) = 0 := by simp [X,D.A.origin]
theorem Y_zero : D.Y (z,0) = (z,c) := by simp [Y,D.W_zero]
theorem Z_zero : D.Z (z,c) = (z,0) := by simp [Z,D.X_zero]

theorem q_hol : AnalyticAt ℂ D.q z := by
  have h : AnalyticAt ℂ D.A.q (z-z) := by rw [sub_self]; exact D.A.q_hol
  exact h.comp (f := fun x => x-z) (analyticAt_id.sub analyticAt_const)

theorem W_hol : AnalyticAt ℂ D.W (z,0) := by
  have h : AnalyticAt ℂ (⇑D.A.e.symm) ((z,(0:ℂ))-(z,0)) := by rw [sub_self]; exact D.A.inverse
  exact (analyticAt_snd.comp (h.comp (f := fun x => x-(z,0))
    (analyticAt_id.sub analyticAt_const))).add analyticAt_const

theorem X_hol : AnalyticAt ℂ D.X (z,c) := by
  have h : AnalyticAt ℂ (⇑D.A.e) ((z,c)-(z,c)) := by rw [sub_self]; exact D.A.forward
  exact analyticAt_snd.comp (h.comp (f := fun x => x-(z,c)) (analyticAt_id.sub analyticAt_const))

theorem Y_hol : AnalyticAt ℂ D.Y (z,0) := analyticAt_fst.prod D.W_hol
theorem Z_hol : AnalyticAt ℂ D.Z (z,c) := analyticAt_fst.prod D.X_hol

theorem g_hol : AnalyticAt ℂ D.g (z,0) :=
  (show AnalyticAt ℂ D.I.g (D.Y (z,0)) by rw [D.Y_zero]; exact D.I.unit).comp D.Y_hol

theorem g_ne : D.g (z,0) ≠ 0 := by rw [g,D.Y_zero]; exact D.I.regular

theorem Y_lim : Tendsto D.Y (𝓝 (z,0)) (𝓝 (z,c)) := D.Y_zero ▸ D.Y_hol.continuousAt.tendsto
theorem Z_lim : Tendsto D.Z (𝓝 (z,c)) (𝓝 (z,0)) := D.Z_zero ▸ D.Z_hol.continuousAt.tendsto

theorem Z_eq (x : ℂ × ℂ) : D.Z x = D.A.e (x-(z,c)) + (z,0) := by
  apply Prod.ext
  · simp [Z,D.A.base]
  · simp [Z,X]

theorem Y_eq : ∀ᶠ x in 𝓝 (z,(0:ℂ)), D.Y x = D.A.e.symm (x-(z,0)) + (z,c) := by
  have ht : Tendsto (fun p => p - (z,(0:ℂ))) (𝓝 (z,0)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (z,(0:ℂ))) (𝓝 (z,0))).sub_const (z,0)
  filter_upwards [ht.eventually D.A.equation_14] with x h
  apply Prod.ext
  · simp [Y,h.1]
  · rfl

theorem right : D.Y ∘ D.Z =ᶠ[𝓝 (z,c)] id := by
  have ht : Tendsto (fun p => p - (z,c)) (𝓝 (z,c)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (z,(c:ℂ))) (𝓝 (z,c))).sub_const (z,c)
  filter_upwards [D.Z_lim.eventually D.Y_eq,ht.eventually (D.A.e.eventually_left_inverse D.A.source)]
    with p hy he
  rw [Function.comp_apply,hy,D.Z_eq,add_sub_cancel_right,he,sub_add_cancel,id_eq]

theorem left : D.Z ∘ D.Y =ᶠ[𝓝 (z,0)] id := by
  have ht : Tendsto (fun p => p - (z,(0:ℂ))) (𝓝 (z,0)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (z,(0:ℂ))) (𝓝 (z,0))).sub_const (z,0)
  filter_upwards [D.Y_eq,ht.eventually (D.A.e.eventually_right_inverse D.A.target)]
    with p hy he
  rw [Function.comp_apply,D.Z_eq,hy,add_sub_cancel_right,he,sub_add_cancel,id_eq]

theorem W_ne : fderiv ℂ D.W (z,0) (0,1) ≠ 0 := by
  have hZ : AnalyticAt ℂ D.Z (D.Y (z,0)) := by rw [D.Y_zero]; exact D.Z_hol
  have hd := D.left.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hZ.differentiableAt D.Y_hol.differentiableAt,
    fderiv_id] at hd
  have he := DFunLike.congr_fun hd ((0,1):ℂ × ℂ)
  intro hn
  have hy : fderiv ℂ D.Y (z,0) (0,1) = 0 := by
    rw [show fderiv ℂ D.Y (z,0) = _ from
      ((hasFDerivAt_fst (𝕜 := ℂ)).prodMk D.W_hol.differentiableAt.hasFDerivAt).fderiv]
    exact Prod.ext rfl hn
  simp [hy] at he
  exact zero_ne_one (congrArg Prod.snd he : (0:ℂ) = 1)

theorem eq_V : D.I.V ∘ D.Y =ᶠ[𝓝 (z,0)] D.V := by
  have ht : Tendsto (fun p => p - (z,(0:ℂ))) (𝓝 (z,0)) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (z,(0:ℂ))) (𝓝 (z,0))).sub_const (z,0)
  filter_upwards [D.Y_eq,ht.eventually D.A.equation_14] with x hy he
  rw [Function.comp_apply,hy]
  simpa [V,AffineIntegral.shifted,q] using he.2

theorem real : ∀ᶠ x in 𝓝 (z,(0:ℂ)), affinePoint (D.Y x) ∈ M ↔ (D.V x).im = 0 := by
  filter_upwards [D.Y_lim.eventually D.I.real,D.eq_V] with x h h'
  rw [h,← h']
  rfl

def domain (R : ℝ) (t : ℂ) := {s | 0 < height (D.V (t,s)) ∧ ‖D.V (t,s)‖ < R}

end Levi.ConePencil.MorseChart
