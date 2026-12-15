import Levi.JBase
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Diagonal symmetry and entry from the coordinate line

For a nonzero affine coordinate u, use the principal argument of u^N
to choose a root of unity, N = d² + d + 1. The point on the line has
one zero coordinate. Its first derivative points into the narrow sector
after rotation, as seen by dividing this coordinate by a positive real
parameter and using continuity of the arguments at the resulting limit.
This is the non-vertex case of Corrêa–Reis, arXiv:2611.12402, Lemma 25.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology
variable {d : ℕ} {S : Set Vec} {ζ : ℂ}

def diagonal (d : ℕ) (ζ : ℂ) (v : Vec) : Vec :=
  fun i => ![ζ,(ζ^d)⁻¹,1] i * v i

theorem diagonal_smul (d : ℕ) (ζ c : ℂ) (v : Vec) :
    diagonal d ζ (c • v) = c • diagonal d ζ v := by
  funext i
  exact mul_left_comm _ _ _

theorem diagonal_inv (d : ℕ) (hζ : ζ ≠ 0) (v : Vec) :
    diagonal d ζ⁻¹ (diagonal d ζ v) = v := by
  funext i
  fin_cases i <;> simp [diagonal,hζ,pow_ne_zero _ hζ,← mul_assoc]

theorem diagonal_J (hζ : ζ ≠ 0) (hN : ζ ^ (d^2 + d + 1) = 1) (v : Vec) :
    J d (diagonal d ζ v) = ζ^d • diagonal d ζ (J d v) := by
  have hi : ((ζ^d)^d)⁻¹ = ζ^d * ζ := by
    apply mul_left_cancel₀ (pow_ne_zero d (pow_ne_zero d hζ))
    rw [mul_inv_cancel₀ (pow_ne_zero d (pow_ne_zero d hζ)),← mul_assoc,← pow_mul,
      ← pow_add,← pow_succ,← sq]
    exact hN.symm
  funext i
  fin_cases i
  · change ((ζ^d)⁻¹ * v 1)^d = ζ^d * (ζ * v 1^d)
    rw [mul_pow,inv_pow,hi,mul_assoc]
  · change (1 * v 2)^d = ζ^d * ((ζ^d)⁻¹ * v 2^d)
    rw [one_mul,mul_inv_cancel_left₀ (pow_ne_zero _ hζ)]
  · change (ζ * v 0)^d = ζ^d * (1 * v 0^d)
    rw [one_mul,mul_pow]

theorem Trapped.diagonal_preimage (hs : Trapped d S) (hζ : ζ ≠ 0)
    (hN : ζ ^ (d^2 + d + 1) = 1) : Trapped d (diagonal d ζ ⁻¹' S) where
  closed := hs.closed.preimage (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  scale := by
    intro v hv c
    rw [mem_preimage,diagonal_smul]
    exact hs.scale hv c
  regular := by
    intro v hv hn c he
    have hn' : diagonal d ζ v ≠ 0 := by
      intro hz
      apply hn
      rw [← diagonal_inv d hζ v,hz]
      funext i
      simp [diagonal]
    apply hs.regular hv hn' (ζ^d * c)
    rw [diagonal_J hζ hN,he,diagonal_smul,mul_smul]
  arc := by
    intro v hv hn a
    have hn' : diagonal d ζ v ≠ 0 := by
      intro hz
      apply hn
      rw [← diagonal_inv d hζ v,hz]
      funext i
      simp [diagonal]
    obtain ⟨u,hu,hd,hm⟩ := hs.arc hv hn' (a / ζ^d)
    rw [diagonal_J hζ hN,← mul_smul,div_mul_cancel₀ _ (pow_ne_zero d hζ)] at hd
    refine ⟨fun t => diagonal d ζ⁻¹ (u t), ?_, ?_, ?_⟩
    · change diagonal d ζ⁻¹ (u 0) = v
      rw [hu,diagonal_inv d hζ]
    · have h : HasDerivAt (fun t => diagonal d ζ⁻¹ (u t))
          (diagonal d ζ⁻¹ (a • diagonal d ζ (J d v))) 0 :=
        hasDerivAt_pi.mpr (fun i => (hasDerivAt_pi.mp hd i).const_mul _)
      rwa [diagonal_smul,diagonal_inv d hζ] at h
    · filter_upwards [hm] with t ht
      have he := diagonal_inv d (inv_ne_zero hζ) (u t)
      rw [inv_inv] at he
      rwa [mem_preimage,he]

/-- Choosing the rotation without a discretized argument or a rounding convention. -/
theorem narrow_root (hd : 2 ≤ d) {u : ℂ} (hu : u ≠ 0) :
    ∃ ζ w : ℂ, ζ ≠ 0 ∧ ζ^(d^2 + d + 1) = 1 ∧ ζ * w = u ∧ w ≠ 0 ∧
      (d:ℝ) * |w.arg| < Real.pi / 2 := by
  let N := d^2 + d + 1
  let θ := (u^N).arg / (N : ℝ)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 2 * (d:ℝ) < (N:ℝ) := by
    simp only [N,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    nlinarith
  have hn : (0:ℝ) < N := by linarith
  have hb : |θ| ≤ Real.pi / (N:ℝ) := by
    rw [show θ = _ from rfl,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) hn.le
  have hb' : |θ| < Real.pi := by
    apply lt_of_le_of_lt hb
    rw [div_lt_iff₀ hn]
    exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)
  have ha : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(abs_lt.mp hb').1,(abs_lt.mp hb').2.le⟩
  let w := polar ‖u‖ θ
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw : w ≠ 0 := polar_ne hp θ
  have hwarg : w.arg = θ := by
    unfold w polar
    rw [Complex.exp_mul_I,Complex.arg_mul_cos_add_sin_mul_I hp ha]
  have hwp : w ^ N = u ^ N := by
    unfold w
    rw [polar_pow,show (N:ℝ) * θ = (u^N).arg from mul_div_cancel₀ _ hn.ne',
      ← norm_pow]
    exact Complex.norm_mul_exp_arg_mul_I _
  refine ⟨u/w,w,div_ne_zero hu hw,?_,div_mul_cancel₀ _ hw,hw,?_⟩
  · change (u/w)^N = 1
    rw [div_pow,hwp,div_self (pow_ne_zero _ hu)]
  · rw [hwarg]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    rw [← mul_div_assoc,div_lt_div_iff₀ hn (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_lt_mul_of_pos_left hN Real.pi_pos]

/-- At a simple zero with positive real derivative one, the argument tends
to zero from the right and the values are eventually nonzero. -/
private theorem argument_at_zero {y : ℝ → ℂ} (hy : y 0 = 0) (hd : HasDerivAt y 1 0) :
    Tendsto (fun t => (y t).arg) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), y t ≠ 0 := by
  have hs : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ):ℂ) * y t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [zero_add,hy,sub_zero,Complex.real_smul] using
      hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have ha := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hs
  rw [Complex.arg_one] at ha
  refine ⟨ha.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.arg_real_mul (y t) (inv_pos.mpr (show 0 < t from ht))
  · filter_upwards [hs.eventually_ne one_ne_zero] with t ht
    exact right_ne_zero_of_mul ht

theorem entry_at_line (hd : 2 ≤ d) (hs : Trapped d S) {w : ℂ} (hw : w ≠ 0)
    (ha : (d:ℝ) * |w.arg| < Real.pi / 2) (hv : ![w,0,1] ∈ S) :
    ∃ r θ : Tri, (∀ i, 0 < r i) ∧ (d:ℝ) * spread θ < Real.pi / 2 ∧ vec r θ ∈ S := by
  have hn : (![w,0,1] : Vec) ≠ 0 := fun he => hw (congrFun he 0)
  have hl : w ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,hw⟩
    intro he
    rw [he,abs_of_pos Real.pi_pos] at ha
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  obtain ⟨u,h0,hu,hm⟩ := hs.arc hv hn 1
  rw [one_smul] at hu
  let L := 𝓝[>] (0:ℝ)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) L (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ht' : Tendsto (fun t : ℝ => u (t:ℂ)) L (𝓝 ![w,0,1]) := by
    simpa only [h0] using hu.continuousAt.tendsto.comp ht
  have hx : Tendsto (fun t : ℝ => u (t:ℂ) 0) L (𝓝 w) :=
    (continuous_apply 0).continuousAt.tendsto.comp ht'
  have hz : Tendsto (fun t : ℝ => u (t:ℂ) 2) L (𝓝 1) :=
    (continuous_apply 2).continuousAt.tendsto.comp ht'
  have hy : HasDerivAt (fun t : ℝ => u (t:ℂ) 1) 1 0 := by
    have hy' : HasDerivAt (fun z : ℂ => u z 1) 1 (↑(0:ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      have h1 := hasDerivAt_pi.mp hu 1
      change HasDerivAt _ ((1:ℂ)^d) _ at h1
      rwa [one_pow] at h1
    exact hy'.comp_ofReal
  obtain ⟨hyarg,hny⟩ := argument_at_zero (y := fun t : ℝ => u (t:ℂ) 1)
    (by simp [h0]) hy
  let A := fun (t : ℝ) (i : Fin 3) => (u (t:ℂ) i).arg
  have hxarg : Tendsto (fun t => A t 0) L (𝓝 w.arg) :=
    (Complex.continuousAt_arg hl).tendsto.comp hx
  have hzarg : Tendsto (fun t => A t 2) L (𝓝 0) := by
    simpa only [Complex.arg_one] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hz
  have hlim : Tendsto (fun t => spread (A t)) L (𝓝 |w.arg|) := by
    have he : max (max w.arg 0) 0 - min (min w.arg 0) 0 = |w.arg| := by
      rcases le_total 0 w.arg with h|h
      · rw [max_eq_left h,max_eq_left h,min_eq_right h,min_self,sub_zero,abs_of_nonneg h]
      · rw [min_eq_left h,min_eq_left h,max_eq_right h,max_self,zero_sub,abs_of_nonpos h]
    rw [← he]
    exact ((hxarg.max hyarg).max hzarg).sub ((hxarg.min hyarg).min hzarg)
  obtain ⟨t,htm,hxt,hyt,hzt,hst⟩ := ((ht.eventually hm).and ((hx.eventually_ne hw).and
    (hny.and ((hz.eventually_ne one_ne_zero).and
      ((hlim.const_mul (d:ℝ)).eventually_lt_const ha))))).exists
  refine ⟨fun i => ‖u (t:ℂ) i‖, A t, ?_,hst,?_⟩
  · intro i
    apply norm_pos_iff.mpr
    fin_cases i
    · exact hxt
    · exact hyt
    · exact hzt
  · have he : vec (fun i => ‖u (t:ℂ) i‖) (A t) = u (t:ℂ) :=
      funext fun i => Complex.norm_mul_exp_arg_mul_I _
    rwa [he]

/-- A trapped set meeting the coordinate line away from its vertices
produces a trapped set containing a point in the open angular sector. -/
theorem sector_entry (hd : 2 ≤ d) (hs : Trapped d S) {v : Vec} (hv : v ∈ S)
    (hx : v 0 ≠ 0) (hy : v 1 = 0) (hz : v 2 ≠ 0) :
    ∃ T : Set Vec, Trapped d T ∧ ∃ r θ : Tri, (∀ i, 0 < r i) ∧
      (d:ℝ) * spread θ < Real.pi / 2 ∧ vec r θ ∈ T := by
  obtain ⟨ζ,w,hζ,hN,hzw,hw,ha⟩ := narrow_root hd (mul_ne_zero (inv_ne_zero hz) hx)
  have hT := hs.diagonal_preimage hζ hN
  refine ⟨_,hT,entry_at_line hd hT hw ha ?_⟩
  rw [mem_preimage]
  have he : diagonal d ζ ![w,0,1] = (v 2)⁻¹ • v := by
    funext i
    fin_cases i <;> simp [diagonal,hzw,hy,hz]
  rw [he]
  exact hs.scale hv _

end Levi.CP2.Jouanolou
