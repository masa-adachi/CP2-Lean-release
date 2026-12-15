import Levi.TenDefs
import Levi.TenTubeBase

/-!
# Dilation in one fixed affine chart

The formula on homogeneous coordinates is linear, including along the
hyperplane at infinity. The induced projective maps near the identity
are jointly continuous, using a local affine lift in the source.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology ConeMetric

variable {x : P} {v : Vec} {t : ℂ}

private theorem dil_smul (i : Fin 3) (o : D₂) (t a : ℂ) (v : Vec) :
    dil i o t (a • v) = a • dil i o t v := by
  rw [dil,dil,smul_add,smul_smul,smul_smul,smul_smul,Pi.smul_apply,smul_eq_mul,
    mul_comm t a,mul_left_comm (1 - t)]

theorem moved_point (i : Fin 3) (o : D₂) (t : ℂ) (hv : v ≠ 0) :
    moved i o t (point v) = point (dil i o t v) := by
  obtain ⟨a,ha,he⟩ := liftP_smul hv
  rw [moved,he,dil_smul]
  rcases eq_or_ne (dil i o t v) 0 with hz|hz
  · rw [hz,smul_zero]
  · exact point_scalar hz ha

theorem moved_affine (i : Fin 3) (o : D₂) (t : ℂ) (z : D₂) :
    moved i o t ((chart i).symm (o+z)) = (chart i).symm (o+t • z) := by
  have he : dil i o t (rep i (o+z)) = rep i (o+t • z) := by
    funext j
    rcases (show ∀ a b : Fin 3, b = a ∨ b = a+1 ∨ b = a+2 by decide) i j with h|h|h <;>
      subst j <;> simp [dil] <;> ring
  have hs (w : D₂) : (chart i).symm w = point (rep i w) := (point_eq (rep_ne i w)).symm
  rw [hs,hs,moved_point _ _ _ (rep_ne _ _),he]

theorem moved_one (i : Fin 3) (o : D₂) (x : P) : moved i o 1 x = x := by
  simp [moved,dil]

theorem moved_tendsto (i : Fin 3) (o : D₂) (x : P) :
    Tendsto (fun p : P × ℂ => moved i o p.2 p.1) (𝓝 (x,1)) (𝓝 x) := by
  obtain ⟨j,hj⟩ := chart_cover x
  let R := rep j ∘ chart j
  let f (p : P × ℂ) := dil i o p.2 (R p.1)
  have hc : ContinuousAt (fun p : P × ℂ => R p.1) (x,1) :=
    ((continuous_rep j).continuousAt.comp (f := chart j) ((chart j).continuousAt hj)).comp
      (x := ((x,1):P × ℂ)) (f := Prod.fst) continuousAt_fst
  have hd : ContinuousAt f (x,1) :=
    (continuousAt_snd.smul hc).add (((continuousAt_const.sub continuousAt_snd).mul
      ((continuous_apply i).continuousAt.comp hc)).smul continuousAt_const)
  have he : f (x,1) = R x := by simp [f,dil]
  have hr (w : P) (hw : w ∈ (chart j).source) : point (R w) = w :=
    (point_eq (rep_ne _ _)).trans ((chart j).left_inv hw)
  have hn : f (x,1) ≠ 0 := by rw [he]; exact rep_ne _ _
  have ht := ((continuousAt_point hn).comp (f := f) hd).tendsto
  rw [Function.comp_apply,he,hr x hj] at ht
  apply ht.congr'
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((chart j).open_source.mem_nhds hj)]
    with p hp
  exact (moved_point i o p.2 (rep_ne j (chart j p.1))).symm.trans
    (congrArg (moved i o p.2) (hr p.1 hp))

theorem dil_ne (i : Fin 3) (o : D₂) (ht : t ≠ 0) (hv : v ≠ 0) : dil i o t v ≠ 0 := by
  intro h
  have hi : v i = 0 := by
    have e : dil i o t v i = v i := by simp [dil]; ring
    exact e.symm.trans (congrFun h i)
  simp [dil,hi,ht,hv] at h

theorem dil_diff (i : Fin 3) (o : D₂) (t : ℂ) : Differentiable ℂ (dil i o t) := by
  have hp : Differentiable ℂ (fun v : Vec => v i) :=
    (ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).differentiable
  exact ((differentiable_const t).smul differentiable_id).add
    (((differentiable_const (1-t)).mul hp).smul (differentiable_const _))

end Levi.CP2.Ten
