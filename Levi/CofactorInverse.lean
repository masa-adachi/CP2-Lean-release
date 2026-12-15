import Levi.CofactorIdentities

/-!
# Inverse coordinates and positivity of the cofactor symbol

Differentiating the inverse chart along a lift recovers both coordinate
directions. Its derivative vanishes in the radial direction. Cramer's
formula then identifies the cofactor fields with the images of the
three standard basis vectors, multiplied by the common nonzero minor.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse.Plaque

variable {e : PartialHomeomorph P Pair} {U : Set Pair} {H : Pair → Vec} {x : Pair}

theorem lift_left (h : LiftOn e U H) (hx : x ∈ U) (ha : AnalyticAt ℂ (e ∘ point) (H x)) :
    (∀ w : Pair, fderiv ℂ (e ∘ point) (H x) (fderiv ℂ H x w) = w) ∧
      fderiv ℂ (e ∘ point) (H x) (H x) = 0 := by
  obtain ⟨hH,hn,_⟩ := h.2.2 x hx
  constructor
  · have he : (e ∘ point) ∘ H =ᶠ[𝓝 x] id := by
      filter_upwards [h.1.mem_nhds hx] with y hy
      simp only [Function.comp_apply,(h.2.2 y hy).2.2,e.right_inv (h.2.1 hy),id_eq]
    have hd := (ha.differentiableAt.hasFDerivAt.comp x hH.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq he)
    exact fun w => DFunLike.congr_fun hd w
  · have hr : HasDerivAt (fun z : ℂ => z • H x) (H x) 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℂ)).smul_const (H x)
    have he : (e ∘ point) ∘ (fun z : ℂ => z • H x) =ᶠ[𝓝 1] fun _ => e (point (H x)) := by
      filter_upwards [continuousAt_id.eventually_ne (show id (1 : ℂ) ≠ 0 from one_ne_zero)]
        with z hz
      have hn' := smul_ne_zero (show z ≠ 0 from hz) hn
      apply congrArg e
      rw [point_eq hn',point_eq hn]
      exact ((mk_eq_iff hn hn').mpr ⟨z,hz,rfl⟩).symm
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 hr (one_smul ℂ _).symm).unique
      ((hasDerivAt_const (1 : ℂ) (e (point (H x)))).congr_of_eventuallyEq he)

theorem cof_image (h : LiftOn e U H) (hx : x ∈ U) (ha : AnalyticAt ℂ (e ∘ point) (H x))
    (j : Fin 3) :
    cof H j x = delta H x • fderiv ℂ (e ∘ point) (H x) (unitVec j) := by
  obtain ⟨hl,hr⟩ := lift_left h hx ha
  rw [← hl (cof H j x),cramer,map_sub,map_smul,map_smul,hr,smul_zero,sub_zero]

private theorem minors_zero (b c : Vec) (h : ∀ i : Fin 3, det3 (unitVec i) b c = 0)
    (i : Fin 3) : b i • c = c i • b := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp [det3,unitVec,Pi.single_apply,sub_eq_zero] at h₀ h₁ h₂
  funext j
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (c i)]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h₀ | exact h₀.symm | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm

theorem delta_ne (h : LiftOn e U H) (hx : x ∈ U) (ha : AnalyticAt ℂ (e ∘ point) (H x)) :
    delta H x ≠ 0 := by
  obtain ⟨hl,_⟩ := lift_left h hx ha
  intro hd
  have hm (j : Fin 3) : minor0 H j x = 0 := by
    have he := cramer H j x
    rw [cof_image h hx ha,hd,zero_smul,zero_smul,map_zero,zero_sub,eq_neg_iff_add_eq_zero,
      zero_add] at he
    exact (smul_eq_zero.mp he).resolve_right (h.2.2 x hx).2.1
  have hb : colX H x ≠ 0 := by
    intro he
    have hf := hl (1,0)
    rw [show fderiv ℂ H x (1,0) = 0 from he,map_zero] at hf
    exact one_ne_zero (congrArg Prod.fst hf.symm : (1 : ℂ) = 0)
  obtain ⟨i,hi⟩ := nonzero_coord hb
  have hbc := congrArg (fderiv ℂ (e ∘ point) (H x))
    (minors_zero (colX H x) (colY H x) hm i)
  rw [map_smul,map_smul,colX,colY,hl,hl] at hbc
  exact hi (by simpa [colX] using congrArg Prod.snd hbc)

private theorem vanish_complex_smul (l : Cot Pair) (v : Pair) (h : rankC v l l ≤ 0)
    (c : ℂ) : l (c • v) = 0 := by
  change l v * l v + l (Complex.I • v) * l (Complex.I • v) ≤ 0 at h
  have hv : l v = 0 := by nlinarith only [h,sq_nonneg (l (Complex.I • v))]
  have hi : l (Complex.I • v) = 0 := by nlinarith only [h,sq_nonneg (l v)]
  have he : c • v = c.re • v + c.im • (Complex.I • v) := by
    have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
      simp only [Complex.real_smul,mul_one,Complex.re_add_im]
    exact (congrArg (fun a : ℂ => a • v) hc).trans (by
      rw [add_smul,smul_assoc,smul_assoc,one_smul])
  rw [he,map_add,map_smul,map_smul,hv,hi,smul_zero,smul_zero,add_zero]

theorem symbol_pos (h : LiftOn e U H) (hx : x ∈ U) (ha : AnalyticAt ℂ (e ∘ point) (H x))
    (l : Cot Pair) (hl : l ≠ 0) : 0 < symbol H x l l := by
  have hw : 0 < scaleW H x := pow_pos (inv_pos.mpr (weight_pos (h.2.2 x hx).2.1)) 2
  simp only [symbol,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul]
  apply mul_pos hw
  apply Finset.sum_pos'
  · intro j _
    let v := cof H j x
    change 0 ≤ l v * l v + l (Complex.I • v) * l (Complex.I • v)
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_contra hn
  have hn' (j : Fin 3) : rankC (cof H j x) l l ≤ 0 :=
    le_of_not_gt fun hp => hn ⟨j,Finset.mem_univ _,hp⟩
  have hz (u : Vec) : l (fderiv ℂ (e ∘ point) (H x) u) = 0 := by
    have hu : u = ∑ j, u j • unitVec j := by
      funext i
      simp [unitVec,Finset.sum_apply,Pi.single_apply]
    rw [hu,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hc := vanish_complex_smul l _ (hn' j) (u j / delta H x)
    rw [cof_image h hx ha,smul_smul,div_mul_cancel₀ _ (delta_ne h hx ha)] at hc
    rw [map_smul]
    exact hc
  apply hl
  apply ContinuousLinearMap.ext
  intro w
  simpa only [(lift_left h hx ha).1,ContinuousLinearMap.zero_apply] using hz (fderiv ℂ H x w)

end Levi.CP2.ConeMetric
