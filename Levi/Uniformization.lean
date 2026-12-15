import Levi.DiskMinimizer
import Levi.DiskBlaschke

/-!
# Uniformizing an open subset of the unit disk in the lifting formulation

Minimize the derivative norm at zero among disk self-maps sending zero
to x and lifting test disks in Ω through every prescribed preimage.
If the minimizing map takes a value outside Ω at a, precompose with a
two-sheeted Blaschke map branched over a. This preserves every required
lifting and strictly decreases the derivative norm.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1
variable {Ω : Set ℂ} {x : ℂ}

theorem uniformizedAt_of_subset_disk (ho : IsOpen Ω) (hb : Ω ⊆ 𝔻) (hx : x ∈ Ω) :
    UniformizedAt Ω x := by
  obtain ⟨F,hF,hL,hmin⟩ := exists_lifting_minimizer ho hb (hb hx)
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hn := hL.noncritical hF.hol ho h0 (by rwa [hF.center])
  refine ⟨F,⟨hF.center,hF.hol,?_⟩,hL,hn⟩
  intro a ha
  by_contra h
  have hne : a ≠ 0 := by
    rintro rfl
    exact h (by rwa [hF.center])
  obtain ⟨Q,hQ,hQ',hsmall⟩ := branched_disk ha hne
  have hcomp : DiskAt 𝔻 x (F ∘ Q) :=
    ⟨by simp [hQ.center,hF.center],hF.hol.comp hQ.hol hQ.image,hF.image.comp hQ.image⟩
  have hle := hmin (F ∘ Q) hcomp (hL.comp_omitting hQ hQ' h)
  rw [deriv_comp _ (hF.hol.differentiableAt (isOpen_ball.mem_nhds (hQ.image h0)))
    (hQ.hol.differentiableAt (isOpen_ball.mem_nhds h0)),norm_mul,hQ.center] at hle
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hsmall)

end Levi.Transverse
