import Levi.BoundedUniformization

/-!
# Sheets and the image of a uniformizing disk

Over an open ball in the target, every point of the inverse image
lies on a holomorphic section over the whole ball. This follows by
normalizing an affine test disk with a disk automorphism.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1

variable {Ω : Set ℂ} {x z : ℂ} {F : ℂ → ℂ}

/-- A sheet through the prescribed point over a complete target ball. -/
theorem LiftsAtAllCenters.sheet (hl : LiftsAtAllCenters Ω F)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : ball c r ⊆ Ω)
    (hz : z ∈ 𝔻) (hfz : F z ∈ ball c r) :
    ∃ s : ℂ → ℂ, MapsTo s (ball c r) 𝔻 ∧ DifferentiableOn ℂ s (ball c r) ∧
      (∀ y ∈ ball c r, F (s y) = y) ∧ s (F z) = z := by
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let u := fun w : ℂ => w * (r:ℂ) + c
  let v := fun y : ℂ => (y - c) / (r:ℂ)
  have hu : MapsTo u 𝔻 (ball c r) := by
    intro w hw
    rw [mem_ball,dist_eq_norm,show u w = _ from rfl,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_left hr (mem_ball_zero_iff.mp hw)
  have hv : MapsTo v (ball c r) 𝔻 := by
    intro y hy
    rw [mem_ball_zero_iff,show v y = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,div_lt_one hr,← dist_eq_norm]
    exact hy
  have he (y : ℂ) : u (v y) = y := by simp [u,v,hn]
  let b := v (F z)
  have hb : b ∈ 𝔻 := hv hfz
  have hmb : -b ∈ 𝔻 := by simpa using hb
  have h₁ := shift_disk hb
  have h₂ := shift_disk hmb
  have hu' : DifferentiableOn ℂ u 𝔻 := (differentiableOn_id.mul_const _).add_const _
  have hv' : DifferentiableOn ℂ v (ball c r) := (differentiableOn_id.sub_const _).div_const _
  have htest : DiskAt Ω (F z) (u ∘ shift b) :=
    ⟨(congrArg u h₁.center).trans (he _),hu'.comp h₁.hol h₁.image,
      (hu.comp h₁.image).mono_right hs⟩
  obtain ⟨φ,hφ,hg⟩ := hl z hz _ htest
  refine ⟨φ ∘ (shift (-b) ∘ v), hφ.image.comp (h₂.image.comp hv),
    hφ.hol.comp (h₂.hol.comp hv' hv) (h₂.image.comp hv),?_,?_⟩
  · intro y hy
    have h := hg (h₂.image (hv hy))
    simp only [Function.comp_apply,shift_symm hb (hv hy),he] at h
    exact h
  · have hshift : shift (-b) b = 0 := by simp [shift]
    change φ (shift (-b) b) = z
    rw [hshift,hφ.center]

/-- The lifting disk covers the entire component of its center. -/
theorem DiskAt.image_of_lifts (h : DiskAt Ω x F) (hl : LiftsAtAllCenters Ω F)
    (ho : IsOpen Ω) : F '' 𝔻 = connectedComponentIn Ω x := by
  have hx : x ∈ F '' 𝔻 := ⟨0,mem_ball_self one_pos,h.center⟩
  have hc := (convex_ball (0:ℂ) 1).isPreconnected.image F h.hol.continuousOn
  refine Subset.antisymm (hc.subset_connectedComponentIn hx h.image.image_subset) ?_
  let K := connectedComponentIn Ω x
  have step (a : ℂ) (ha : a ∈ K) : ∀ᶠ b in 𝓝[K] a, a ∈ F '' 𝔻 ↔ b ∈ F '' 𝔻 := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (connectedComponentIn_subset Ω x ha))
    have h₁ {b d : ℂ} (hb : b ∈ ball a r) (hd : d ∈ ball a r) (hmem : b ∈ F '' 𝔻) :
        d ∈ F '' 𝔻 := by
      obtain ⟨z,hz,rfl⟩ := hmem
      obtain ⟨s,hm,_,he,_⟩ := hl.sheet hr hs hz hb
      exact ⟨s d,hm hd,he d hd⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
    exact ⟨h₁ (mem_ball_self hr) hb,h₁ hb (mem_ball_self hr)⟩
  intro y hy
  have hK : IsPreconnected K := isPreconnected_connectedComponentIn
  have h₁ := hK.induction₂ (fun a b => a ∈ F '' 𝔻 ↔ b ∈ F '' 𝔻)
    step (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
    (mem_connectedComponentIn (h.image.image_subset hx)) hy
  exact h₁.mp hx

end Levi.Transverse
