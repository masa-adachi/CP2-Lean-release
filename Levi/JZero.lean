import Levi.JBase
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Meeting a coordinate line from first-order tangency

The cone need only carry curves with the specified derivative at zero.
Choose a point and a pair of coordinates maximising the norm ratio. At
a maximum the complex derivative of the ratio vanishes. In a three-cycle
the largest and smallest coordinates are adjacent, forcing equality of
their moduli. Every pair is then maximal, which yields a radial vector.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology

variable {d : ℕ} {S : Set Vec} {x v : Vec}

private theorem Trapped.ratio_max (hs : Trapped d S)
    (hn : ∀ w ∈ S, w ≠ 0 → ∀ i, w i ≠ 0) (hx : x ∈ S) (hne : x ≠ 0) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ i j, ∀ w ∈ S, w ≠ 0 → ∀ k l,
      ‖w k‖ * ‖v j‖ ≤ ‖v i‖ * ‖w l‖ := by
  let T := Metric.sphere (0 : Vec) 1 ∩ S
  have hc : IsCompact T := (isCompact_sphere _ _).inter_right hs.closed
  have hnorm (w : Vec) (hw : w ∈ S) (hw' : w ≠ 0) : (‖w‖ : ℂ)⁻¹ • w ∈ T := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_,hs.scale hw _⟩
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]
  have ht : T.Nonempty := ⟨_,hnorm x hx hne⟩
  let f := fun (p : Fin 3 × Fin 3) (w : Vec) => ‖w p.1‖ / ‖w p.2‖
  have cont (p : Fin 3 × Fin 3) : ContinuousOn (f p) T :=
    (continuous_apply p.1).norm.continuousOn.div (continuous_apply p.2).norm.continuousOn
      (fun w hw => norm_ne_zero_iff.mpr (hn w hw.2 (sphere_ne hw.1) _))
  choose u hu hm using fun p => hc.exists_isMaxOn ht (cont p)
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun p => f p (u p)) Finset.univ_nonempty
  refine ⟨u p,(hu p).2,sphere_ne (hu p).1,p.1,p.2,?_⟩
  intro w hw hw' k l
  have h := (hm (k,l) (hnorm w hw hw')).trans (hp (k,l) (Finset.mem_univ _))
  change ‖((‖w‖ : ℂ)⁻¹ • w) k‖ / ‖((‖w‖ : ℂ)⁻¹ • w) l‖ ≤ ‖u p p.1‖ / ‖u p p.2‖ at h
  have hnz : (‖w‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw'))
  rw [Pi.smul_apply,Pi.smul_apply,norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hnz)] at h
  exact (div_le_div_iff₀ (norm_pos_iff.mpr (hn _ hw hw' l))
    (norm_pos_iff.mpr (hn _ (hu p).2 (sphere_ne (hu p).1) p.2))).mp h

private theorem Trapped.ratio_critical (hs : Trapped d S)
    (hv : v ∈ S) (hv' : v ≠ 0) {i j : Fin 3} (hi : v i ≠ 0) (hj : v j ≠ 0)
    (hm : ∀ w ∈ S, w ≠ 0 → ‖w i‖ * ‖v j‖ ≤ ‖v i‖ * ‖w j‖) :
    J d v i * v j = J d v j * v i := by
  by_contra h
  have hn := sub_ne_zero.mpr h
  let a := v i * v j / (J d v i * v j - J d v j * v i)
  obtain ⟨u,he,hd,hS⟩ := hs.arc hv hv' a
  have hcoord (k : Fin 3) : HasDerivAt (fun z => u z k) (a * J d v k) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).hasFDerivAt.comp_hasDerivAt 0 hd
  let f := fun z : ℂ => (u z i / u z j) / (v i / v j)
  have h0 : f 0 = 1 := by simp only [f,he,div_self (div_ne_zero hi hj)]
  have hf : HasDerivAt f 1 (↑(0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    apply (((hcoord i).div (hcoord j) (by simpa only [he] using hj)).div_const
      (v i / v j)).congr_deriv
    rw [he]
    unfold a
    field_simp
    ring
  have hloc : IsLocalMax (fun t : ℝ => (f t).re) 0 := by
    have tr : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto 0)
    have hn' := (hcoord j).continuousAt.eventually_ne (show u 0 j ≠ 0 by rwa [he])
    filter_upwards [tr.eventually hS,tr.eventually hn'] with t ht htj
    change (f t).re ≤ (f (↑(0 : ℝ))).re
    rw [Complex.ofReal_zero,h0,Complex.one_re]
    apply (Complex.re_le_norm _).trans
    simp only [f,norm_div]
    apply (div_le_one (div_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj))).mpr
    exact (div_le_div_iff₀ (norm_pos_iff.mpr htj) (norm_pos_iff.mpr hj)).mpr
      (hm _ ht (nonzero_of_coord htj))
  exact one_ne_zero (hloc.hasDerivAt_eq_zero hf.real_of_complex)

theorem Trapped.has_zero (hs : Trapped d S) (hx : x ∈ S) (hne : x ≠ 0) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ i, v i = 0 := by
  by_contra! hn
  obtain ⟨v,hv,hv',i,j,hm⟩ := hs.ratio_max hn hx hne
  have hpos (k : Fin 3) := norm_pos_iff.mpr (hn v hv hv' k)
  have hmax (k : Fin 3) : ‖v k‖ ≤ ‖v i‖ :=
    le_of_mul_le_mul_right (hm v hv hv' k j) (hpos j)
  have hmin (k : Fin 3) : ‖v j‖ ≤ ‖v k‖ :=
    le_of_mul_le_mul_left (hm v hv hv' i k) (hpos i)
  have eq : ‖v i‖ = ‖v j‖ := by
    by_contra hne'
    have hlt : ‖v j‖ < ‖v i‖ := (hmin i).lt_of_ne (Ne.symm hne')
    have ht := hs.ratio_critical hv hv' (hn _ hv hv' i) (hn _ hv hv' j)
      (fun w hw hw' => hm w hw hw' i j)
    have he := congrArg norm ht
    simp only [J,norm_mul,norm_pow] at he
    have hneij : i ≠ j := fun e => hne' (by rw [e])
    have hadj : i+1 = j ∨ j+1 = i := by
      revert hneij
      exact (by decide : ∀ k l : Fin 3, k ≠ l → k+1 = l ∨ l+1 = k) i j
    have hcomp : ‖v (i+1)‖ ≤ ‖v (j+1)‖ := by
      rcases hadj with h|h
      · rw [h]; exact hmin _
      · rw [h]; exact hmax _
    exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀ (hpos _).le hcomp d)
      hlt (hpos j).le (pow_pos (hpos _) d)).ne he
  have all_eq (k : Fin 3) : ‖v k‖ = ‖v i‖ := (hmax k).antisymm (eq ▸ hmin k)
  apply hs.regular hv hv' (J d v j / v j)
  funext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  apply (eq_div_iff (hn _ hv hv' j)).mpr
  apply hs.ratio_critical hv hv' (hn _ hv hv' k) (hn _ hv hv' j)
  intro w hw hw'
  rw [all_eq k]
  exact hm w hw hw' k j

private def cyc (n : Fin 3) (w : Vec) : Vec := fun i => w (i+n)

private theorem cyc_trans (n : Fin 3) (w : Vec) : cyc n (cyc (-n) w) = w := by
  funext i
  simp [cyc,add_assoc]

private theorem cyc_ne (n : Fin 3) (hv : v ≠ 0) : cyc n v ≠ 0 := by
  intro h
  apply hv
  have hh := cyc_trans (-n) v
  rw [neg_neg,h] at hh
  exact hh.symm.trans rfl

private theorem cyc_J (n : Fin 3) (w : Vec) :
    J d (cyc n w) = cyc n (J d w) := by
  funext i
  simp only [cyc,J,add_right_comm i 1 n]

private theorem Trapped.cyclic (hs : Trapped d S) (n : Fin 3) :
    Trapped d (cyc n ⁻¹' S) where
  closed := hs.closed.preimage (continuous_pi fun i => continuous_apply (i+n))
  scale := fun {v} hv c => hs.scale (v := cyc n v) hv c
  regular := by
    intro v hv hn c he
    apply hs.regular hv (cyc_ne n hn) c
    rw [cyc_J,he]
    rfl
  arc := by
    intro v hv hn a
    obtain ⟨u,hu,hd,hm⟩ := hs.arc hv (cyc_ne n hn) a
    have h : cyc (-n) (cyc n v) = v := by simpa only [neg_neg] using cyc_trans (-n) v
    refine ⟨fun t => cyc (-n) (u t),?_,?_,?_⟩
    · exact (congrArg (cyc (-n)) hu).trans h
    · have h' : HasDerivAt (fun t => cyc (-n) (u t))
          (a • cyc (-n) (J d (cyc n v))) 0 :=
        hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mp hd (i + -n))
      rwa [← cyc_J,h] at h'
    · filter_upwards [hm] with t ht
      rwa [mem_preimage,cyc_trans]

private theorem Trapped.vertex (hs : Trapped d S) (hv : v ∈ S)
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 ≠ 0) : (![0,0,1] : Vec) ∈ S := by
  have he : (v 2)⁻¹ • v = (![0,0,1] : Vec) := by
    funext i
    fin_cases i <;> simp [h0,h1,h2]
  exact he ▸ hs.scale hv (v 2)⁻¹

theorem Trapped.line_or_vertex (hs : Trapped d S) (hx : x ∈ S) (hne : x ≠ 0) :
    ∃ T : Set Vec, Trapped d T ∧ ((![0,0,1] : Vec) ∈ T ∨
      ∃ v ∈ T, v 0 ≠ 0 ∧ v 1 = 0 ∧ v 2 ≠ 0) := by
  obtain ⟨v,hv,hv',j,hj⟩ := hs.has_zero hx hne
  let n : Fin 3 := 1 - j
  let T := cyc n ⁻¹' S
  let w := cyc (-n) v
  have ht := hs.cyclic n
  have hw : w ∈ T := by
    change cyc n (cyc (-n) v) ∈ S
    rwa [cyc_trans]
  have hw' : w ≠ 0 := cyc_ne _ hv'
  have h1 : w 1 = 0 := by
    change v (1 + -(1-j)) = 0
    rwa [← sub_eq_add_neg,sub_sub_cancel]
  by_cases h0 : w 0 = 0
  · have h2 : w 2 ≠ 0 := by
      intro hz
      apply hw'
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact hz
    exact ⟨T,ht,Or.inl (ht.vertex hw h0 h1 h2)⟩
  by_cases h2 : w 2 = 0
  · have hu : cyc 1 w ∈ cyc (-1) ⁻¹' T := by
      change cyc (-1) (cyc 1 w) ∈ T
      have he := cyc_trans (-1) w
      rw [neg_neg] at he
      rwa [he]
    exact ⟨_,ht.cyclic (-1),Or.inl ((ht.cyclic (-1)).vertex hu h1 h2 h0)⟩
  exact ⟨T,ht,Or.inr ⟨w,hw,h0,h1,h2⟩⟩

end Levi.CP2.Jouanolou
