import Levi.StraightDefs

/-!
# Passage from an affine straightening to a projective flow box

Differentiating the normalized representative separates any variation on
the cone into a radial term and an affine variation. The radial term is
annihilated by Euler's relation, leaving the scalar of degree d + 2.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Set Topology ConeMetric

variable {d : ℕ} {i : Fin 3} {v : Vec}

theorem chart_normalize (hv : v ≠ 0) (hi : point v ∈ (chart i).source) :
    v = v i • rep i ((chart i ∘ point) v) := by
  have hn := (chart_mem_iff (i := i) hv).mp (by rwa [← point_eq hv])
  rw [Function.comp_apply,point_eq hv,chart_mk i hv]
  funext k
  rw [Pi.smul_apply,smul_eq_mul]
  rcases (show ∀ i k : Fin 3, k = i ∨ k = i+1 ∨ k = i+2 by decide) i k with h|h|h <;>
    subst k <;> simp <;> field_simp

theorem chart_variation (hv : v ≠ 0) (hi : point v ∈ (chart i).source) (w : Vec) :
    w = v i • fderiv ℂ (rep i) ((chart i ∘ point) v) (fderiv ℂ (chart i ∘ point) v w) +
      w i • rep i ((chart i ∘ point) v) := by
  let S := rep i ∘ (chart i ∘ point)
  have hS : DifferentiableAt ℂ S v :=
    (rep_analytic i _).differentiableAt.comp v (chart_point hv hi).differentiableAt
  have he : id =ᶠ[𝓝 v] fun y => y i • S y := by
    filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv),
      (continuousAt_point hv).eventually ((chart i).open_source.eventually_mem hi)] with y hy hi'
    exact chart_normalize hy hi'
  have hp := ((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).hasFDerivAt.smul hS.hasFDerivAt)
  have hd := (hasFDerivAt_id (𝕜 := ℂ) v).unique (hp.congr_of_eventuallyEq he)
  have H := DFunLike.congr_fun hd w
  unfold S at H
  rw [fderiv_comp v (rep_analytic i _).differentiableAt (chart_point hv hi).differentiableAt] at H
  exact H

private theorem rep_variation (i : Fin 3) (x y : PlanePair) (A : Vec) :
    ∑ k, A k * fderiv ℂ (rep i) x y k = A (i+1) * y.1 + A (i+2) * y.2 := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun k => A k * fderiv ℂ (rep i) x y k),
    Fin.sum_univ_three]
  have h₁ := (show ∀ i : Fin 3, i+1 ≠ i by decide) i
  have h₂ := (show ∀ i : Fin 3, i+2 ≠ i by decide) i
  have h₃ := (show ∀ i : Fin 3, i+2 ≠ i+1 by decide) i
  simp [rep_fderiv,h₁,h₂,h₃]

theorem affine_covector (F : Form d) (hv : v ≠ 0) (hi : point v ∈ (chart i).source) (w : Vec) :
    let x := (chart i ∘ point) v
    let y := fderiv ℂ (chart i ∘ point) v w
    ∑ k, F.A v k * w k =
      v i ^ (d+2) * (F.A (rep i x) (i+1) * y.1 + F.A (rep i x) (i+2) * y.2) := by
  let x := (chart i ∘ point) v
  let y := fderiv ℂ (chart i ∘ point) v w
  have he (k : Fin 3) : F.A v k = v i ^ (d+1) * F.A (rep i x) k :=
    (congrArg (fun t => F.A t k) (chart_normalize hv hi)).trans (F.hom _ _ k)
  have hw (k : Fin 3) : w k = v i * fderiv ℂ (rep i) x y k + w i * rep i x k :=
    congrFun (chart_variation hv hi w) k
  calc
    _ = ∑ k, (v i ^ (d+2) * (F.A (rep i x) k * fderiv ℂ (rep i) x y k) +
        (v i ^ (d+1) * w i) * (F.A (rep i x) k * rep i x k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => rw [he,hw]
      rw [pow_succ _ (d+1)]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,F.radial,mul_zero,add_zero,
        rep_variation]

private theorem transverse_multiple (T : PlanePair →L[ℂ] PlanePair) (a b : ℂ)
    (hn : (b,-a) ≠ (0 : PlanePair)) (ht : (T (b,-a)).2 = 0)
    (hr : ∃ w, (T w).2 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w, (T w).2 = c * (a * w.1 + b * w.2) := by
  have expand (w : PlanePair) :
      (T w).2 = w.1 * (T (1,0)).2 + w.2 * (T (0,1)).2 := by
    conv_lhs => rw [show w = w.1 • ((1,0) : PlanePair) + w.2 • ((0,1) : PlanePair) by simp]
    rw [map_add,map_smul,map_smul]
    rfl
  rw [expand] at ht
  change b * (T (1,0)).2 + -a * (T (0,1)).2 = 0 at ht
  have hf : ∃ c, (T (1,0)).2 = c * a ∧ (T (0,1)).2 = c * b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hn (by simp [h,ha])
      simp only [ha,neg_zero,zero_mul,add_zero] at ht
      exact ⟨(T (0,1)).2 / b,by rw [ha,mul_zero]; exact (mul_eq_zero.mp ht).resolve_left hb,
        (div_mul_cancel₀ _ hb).symm⟩
    · refine ⟨(T (1,0)).2 / a,(div_mul_cancel₀ _ ha).symm,?_⟩
      field_simp
      linear_combination -ht
  obtain ⟨c,h₁,h₂⟩ := hf
  have H (w : PlanePair) : (T w).2 = c * (a * w.1 + b * w.2) := by
    rw [expand,h₁,h₂]
    ring
  refine ⟨c,?_,H⟩
  rintro rfl
  obtain ⟨w,hw⟩ := hr
  exact hw (by rw [H,zero_mul])

theorem projective_box (F : Form d) (i : Fin 3) (E : PartialHomeomorph PlanePair PlanePair)
    (ht : E.target = Bidisk)
    (hs : ∀ y ∈ E.source, AnalyticAt ℂ (⇑E) y ∧ vector F i y ≠ 0 ∧
      (fderiv ℂ E y (vector F i y)).2 = 0 ∧ ∃ w, (fderiv ℂ E y w).2 ≠ 0)
    (hb : ∀ z ∈ E.target, AnalyticAt ℂ (⇑E.symm) z) :
    ∃ a : StraightBox F, ∀ p ∈ (chart i).source, chart i p ∈ E.source → p ∈ a.e.source := by
  refine ⟨⟨(chart i).trans E,?_,?_,?_,?_⟩,fun _ hp he => ⟨hp,he⟩⟩
  · rw [PartialHomeomorph.trans_target,show (chart i).target = univ from rfl,
      preimage_univ,inter_univ,ht]
  · intro v hv h
    exact (hs _ h.2).1.comp (f := chart i ∘ point) (chart_point hv h.1)
  · intro z hz
    refine ⟨rep i ∘ E.symm,(rep_analytic i (E.symm z)).comp (hb z hz.1),
      Eventually.of_forall fun y => ⟨rep_ne i _,?_⟩⟩
    exact point_eq (rep_ne i _)
  · intro v hv h
    have hi : point v ∈ (chart i).source := h.1
    have hn := (chart_mem_iff (i := i) hv).mp (by rwa [← point_eq hv])
    let x := (chart i ∘ point) v
    obtain ⟨ha,hf,hd,hr⟩ := hs x h.2
    obtain ⟨c,hc,hc'⟩ := transverse_multiple (fderiv ℂ E x)
      (F.A (rep i x) (i+1)) (F.A (rep i x) (i+2)) hf hd hr
    constructor
    · intro hz
      have hz' (k : Fin 3) : F.A (rep i x) k = 0 := by
        have H : F.A v k = v i ^ (d+1) * F.A (rep i x) k :=
          (congrArg (fun t => F.A t k) (chart_normalize hv hi)).trans (F.hom _ _ k)
        rw [hz,Pi.zero_apply] at H
        exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ hn)
      exact hf (by simp [vector,hz'])
    · refine ⟨c / v i ^ (d+2),div_ne_zero hc (pow_ne_zero _ hn),fun w => ?_⟩
      change (fderiv ℂ (E ∘ (chart i ∘ point)) v w).2 = _
      rw [fderiv_comp v ha.differentiableAt (chart_point hv hi).differentiableAt,
        ContinuousLinearMap.comp_apply,hc',affine_covector F hv hi w]
      rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]

end Levi.CP2.Bundle
