import Levi.DiskAutomorphism

/-!
# A disk self-map with a prescribed omitted branch value

An automorphism moves the omitted target value to zero. A single analytic
square root then gives every required disk lift, with the choice of sign
fixed by the prescribed preimage of the center.
-/

noncomputable section
namespace Levi.Transverse
open Metric Set

local notation "𝔻" => ball (0:ℂ) 1

private theorem exp_half_sq (z : ℂ) : Complex.exp (z / 2) ^ 2 = Complex.exp z := by
  rw [sq, ← Complex.exp_add, show z / 2 + z / 2 = z by ring]

private theorem sq_in_disk {z : ℂ} : z ^ 2 ∈ 𝔻 ↔ z ∈ 𝔻 := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_pow,sq_lt_one_iff_abs_lt_one,
    abs_of_nonneg (norm_nonneg _)]

theorem disk_square_root {b : ℂ} {f : ℂ → ℂ} (hf : DiskAt 𝔻 (b ^ 2) f)
    (hn : ∀ z ∈ 𝔻, f z ≠ 0) :
    ∃ w, DiskAt 𝔻 b w ∧ ∀ z ∈ 𝔻, w z ^ 2 = f z := by
  obtain ⟨L,hd,_,he⟩ := disk_log hf.hol hn
  let w := fun z => b * Complex.exp ((L z - L 0) / 2)
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hw (z : ℂ) (hz : z ∈ 𝔻) : w z ^ 2 = f z := by
    rw [show w z = _ from rfl,mul_pow,exp_half_sq,Complex.exp_sub,he z hz,he 0 h0,← hf.center]
    exact mul_div_cancel₀ _ (hn 0 h0)
  refine ⟨w,⟨by simp [w],(((hd.sub_const _).div_const _).cexp.const_mul _),?_⟩,hw⟩
  intro z hz
  apply sq_in_disk.mp
  rw [hw z hz]
  exact hf.image hz

private theorem branch_strict {s t : ℝ} (hst : s ^ 2 = t) (ht : t < 1) (hs : 0 ≤ s) :
    (1 - t ^ 2)⁻¹ * (2 * s * (1 - s ^ 2)) < 1 := by
  subst t
  have h₁ : 0 < 1 - (s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
  have h₂ : 0 < 1 - s := by nlinarith
  rw [inv_mul_lt_iff₀ h₁,mul_one]
  linarith only [mul_pos (sub_pos.mpr ht) (pow_pos h₂ 2)]


private def branchedMap (a b : ℂ) := shift a ∘ (fun z => shift b z ^ 2)

variable {a b : ℂ}

private theorem branch_lifts (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) :
    LiftsAtAllCenters (𝔻 \ {a}) (branchedMap a b) := by
  intro x hx g hg
  have hma := shift_disk (show -a ∈ 𝔻 by simpa using ha)
  have hmb := shift_disk (show -b ∈ 𝔻 by simpa using hb)
  have hm : MapsTo g 𝔻 𝔻 := fun _ hz => (hg.image hz).1
  have hs : DiskAt 𝔻 (shift b x ^ 2) (shift (-a) ∘ g) := by
    refine ⟨?_,hma.hol.comp hg.hol hm,hma.image.comp hm⟩
    rw [Function.comp_apply,hg.center]
    exact shift_left ha (sq_in_disk.mpr ((shift_disk hb).image hx))
  have hn (z : ℂ) (hz : z ∈ 𝔻) : (shift (-a) ∘ g) z ≠ 0 := by
    intro he
    apply (hg.image hz).2
    apply mem_singleton_iff.mpr
    change shift (-a) (g z) = 0 at he
    rw [← shift_symm ha (hm hz)]
    rw [he,(shift_disk ha).center]
  obtain ⟨w,hw,hw'⟩ := disk_square_root hs hn
  refine ⟨shift (-b) ∘ w,⟨?_,hmb.hol.comp hw.hol hw.image,hmb.image.comp hw.image⟩,?_⟩
  · rw [Function.comp_apply,hw.center,shift_left hb hx]
  · intro z hz
    change shift a (shift b (shift (-b) (w z)) ^ 2) = g z
    rw [shift_symm hb (hw.image hz),hw' _ hz,Function.comp_apply,shift_symm ha (hm hz)]

private theorem branch_deriv (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (he : b ^ 2 = -a) :
    ‖deriv (branchedMap a b) 0‖ < 1 := by
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hb' := ((shift_disk hb).hol.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.pow 2
  have ha' := ((shift_disk ha).hol.differentiableAt
    (isOpen_ball.mem_nhds (sq_in_disk.mpr ((shift_disk hb).image h0)))).hasDerivAt
  have he' : ‖b‖ ^ 2 = ‖a‖ := by rw [← norm_pow,he,norm_neg]
  rw [branchedMap,(ha'.comp 0 hb').deriv,norm_mul,(shift_disk hb).center,he,shift_deriv_neg ha]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,norm_mul,Complex.norm_ofNat,shift_deriv hb]
  exact branch_strict he' (mem_ball_zero_iff.mp ha) (norm_nonneg _)

/-- A branch value missing from the target allows every disk to lift
through a centered disk self-map with a strict derivative loss. -/
theorem branched_disk (ha : a ∈ 𝔻) (hn : a ≠ 0) :
    ∃ Q, DiskAt 𝔻 0 Q ∧ LiftsAtAllCenters (𝔻 \ {a}) Q ∧ ‖deriv Q 0‖ < 1 := by
  let b := Complex.exp (Complex.log (-a) / 2)
  have he : b ^ 2 = -a := (exp_half_sq _).trans (Complex.exp_log (neg_ne_zero.mpr hn))
  have hb : b ∈ 𝔻 := sq_in_disk.mp (by rw [he]; simpa using ha)
  have hm : MapsTo (fun z => shift b z ^ 2) 𝔻 𝔻 :=
    fun _ hz => sq_in_disk.mpr ((shift_disk hb).image hz)
  refine ⟨branchedMap a b,⟨?_,(shift_disk ha).hol.comp ((shift_disk hb).hol.pow 2) hm,
    (shift_disk ha).image.comp hm⟩,branch_lifts ha hb,branch_deriv ha hb he⟩
  change shift a (shift b 0 ^ 2) = 0
  rw [(shift_disk hb).center,he]
  simp [shift]

end Levi.Transverse
