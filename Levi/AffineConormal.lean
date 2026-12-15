import Levi.RealConormal
import Levi.Neighborhood

/-! # Affine tangent vectors as points of the dual projective plane -/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.Jets

namespace Param

def con (i : Fin 3) (z w : D₂) : Vec := fun j =>
  if j = i then w.2 * z.1 - w.1 * z.2 else if j = i + 1 then -w.2 else w.1

@[simp] theorem con_base (i : Fin 3) (z w : D₂) :
    con i z w i = w.2 * z.1 - w.1 * z.2 := by simp [con]

@[simp] theorem con_first (i : Fin 3) (z w : D₂) :
    con i z w (i+1) = -w.2 := by
  have h : ∀ i : Fin 3, i+1 ≠ i := by decide
  simp [con,h]

@[simp] theorem con_second (i : Fin 3) (z w : D₂) :
    con i z w (i+2) = w.1 := by
  have h : ∀ i : Fin 3, i+2 ≠ i := by decide
  have k : ∀ i : Fin 3, i+2 ≠ i+1 := by decide
  simp [con,h,k]

theorem con_ne (i : Fin 3) (z : D₂) {w : D₂} (hw : w ≠ 0) : con i z w ≠ 0 := by
  intro he
  have h₁ := congrFun he (i+1)
  have h₂ := congrFun he (i+2)
  apply hw
  exact Prod.ext (by simpa using h₂) (by simpa using h₁)

theorem con_incident (i : Fin 3) (z : D₂) {w : D₂} (hw : w ≠ 0) :
    Incident ((chart i).symm z) (point (con i z w)) := by
  intro u v hu hv he he'
  obtain ⟨a,_,ha⟩ := (mk_eq_iff (rep_ne i z) hu).mp (he.symm.trans (point_eq hu))
  obtain ⟨b,_,hb⟩ := (mk_eq_iff (con_ne i z hw) hv).mp
    ((point_eq (con_ne i z hw)).symm.trans (he'.symm.trans (point_eq hv)))
  rw [ha,hb,cyclic_sum _ i]
  simp only [Pi.smul_apply,smul_eq_mul,rep_self,rep_first,rep_second,con_base,con_first,con_second]
  ring

theorem con_unique (i : Fin 3) (z : D₂) {w : D₂} (hw : w ≠ 0) (q : P)
    (h : Incident ((chart i).symm z) q)
    (hk : ∀ v : Vec, v ≠ 0 → point v = q → v (i+1) * w.1 + v (i+2) * w.2 = 0) :
    point (con i z w) = q := by
  obtain ⟨v,hv,he⟩ := mk_surjective q
  have hp := (point_eq hv).trans he
  have hh := h _ _ (rep_ne i z) hv (point_eq (rep_ne i z)) hp
  rw [cyclic_sum _ i,rep_self,rep_first,rep_second,mul_one] at hh
  have ht := hk v hv hp
  have hs : ∃ c : ℂ, v (i+1) = c * -w.2 ∧ v (i+2) = c * w.1 := by
    by_cases h₁ : w.1 = 0
    · have h₂ : w.2 ≠ 0 := fun h' => hw (Prod.ext h₁ h')
      rw [h₁,mul_zero,zero_add] at ht
      exact ⟨v (i+1)/(-w.2), (div_mul_cancel₀ _ (neg_ne_zero.mpr h₂)).symm,
        by rw [(mul_eq_zero.mp ht).resolve_right h₂,h₁,mul_zero]⟩
    · refine ⟨v (i+2)/w.1,?_,(div_mul_cancel₀ _ h₁).symm⟩
      field_simp
      linear_combination ht
  obtain ⟨c,h₁,h₂⟩ := hs
  have hvc : v = c • con i z w := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    have H : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
    rcases H i j with rfl|rfl|rfl
    · rw [con_base]
      rw [h₁,h₂] at hh
      linear_combination hh
    · rwa [con_first]
    · rwa [con_second]
  rw [point_eq (con_ne _ _ hw),← he]
  exact (mk_eq_iff _ _).mpr ⟨c,fun hz => hv (by rw [hvc,hz,zero_smul]),hvc⟩

theorem con_diff (i : Fin 3) {u v : D₂ × ℂ → D₂} {x : D₂ × ℂ}
    (hu : DifferentiableAt ℂ u x) (hv : DifferentiableAt ℂ v x) :
    DifferentiableAt ℂ (fun y => con i (u y) (v y)) x := by
  apply differentiableAt_pi.mpr
  intro j
  by_cases hj : j = i
  · simp only [con,hj,if_true]
    exact (hv.snd.mul hu.fst).sub (hv.fst.mul hu.snd)
  by_cases hk : j = i+1
  · simp only [con,if_neg hj,if_pos hk]
    exact hv.snd.neg
  · simp only [con,if_neg hj,if_neg hk]
    exact hv.fst

theorem chart_point_diff {u : Vec} (hu : u ≠ 0) (j : Fin 3)
    (hj : point u ∈ (chart j).source) : DifferentiableAt ℂ (chart j ∘ point) u := by
  rw [point_eq hu,chart_mem_iff hu] at hj
  have a (k : Fin 3) : AnalyticAt ℂ (fun v : Vec => v k) u :=
    (ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).analyticAt u
  have hd := (((a (j+1)).div (a j) hj).prod ((a (j+2)).div (a j) hj)).differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hu] with v hv
  exact (congrArg (chart j) (point_eq hv)).trans (chart_mk j hv)

end Param
end Levi.CP2
