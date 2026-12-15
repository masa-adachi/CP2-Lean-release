import Levi.LiftLimit
import Levi.DiskAutomorphism

/-!
# Minimizing over disk maps with the projection property

The competing maps take values in the ambient unit disk. Their images
are not required to lie inside the desired open set. Only the test disks
in the lifting property must remain in that open set.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1

variable {Ω : Set ℂ} {a x : ℂ} {F Q : ℂ → ℂ}

/-- A map lifting all target disks cannot branch over the open target.
This does not assume that the map is surjective onto the target. -/
theorem LiftsAtAllCenters.noncritical (hL : LiftsAtAllCenters Ω F)
    (hF : DifferentiableOn ℂ F 𝔻) (ho : IsOpen Ω) (ha : a ∈ 𝔻) (ht : F a ∈ Ω) :
    deriv F a ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  let g := fun z : ℂ => z * (r:ℂ) + F a
  have hd (z : ℂ) : HasDerivAt g (r:ℂ) z := (hasDerivAt_mul_const _).add_const _
  have hg : DiskAt Ω (F a) g := by
    refine ⟨by simp [g],fun z _ => (hd z).differentiableAt.differentiableWithinAt,?_⟩
    intro z hz
    apply hs
    rw [mem_ball,dist_eq_norm,show g z = _ from rfl,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_left hr (mem_ball_zero_iff.mp hz)
  obtain ⟨φ,hφ,he⟩ := hL a ha g hg
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have eq : F ∘ φ =ᶠ[𝓝 0] g := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hcomp := eq.deriv_eq
  rw [deriv_comp _ (hF.differentiableAt (isOpen_ball.mem_nhds (hφ.image h0)))
    (hφ.hol.differentiableAt (isOpen_ball.mem_nhds h0)),hφ.center,(hd 0).deriv] at hcomp
  intro hn
  rw [hn,zero_mul] at hcomp
  exact (Complex.ofReal_ne_zero.mpr hr.ne') hcomp.symm

/-- Lifting survives composition with a disk map lifting all disks that
omit the chosen point a, provided the first map sends a outside Ω. -/
theorem LiftsAtAllCenters.comp_omitting (hF : LiftsAtAllCenters Ω F)
    (hQ : DiskAt 𝔻 0 Q) (hL : LiftsAtAllCenters (𝔻 \ {a}) Q)
    (ho : F a ∉ Ω) : LiftsAtAllCenters Ω (F ∘ Q) := by
  intro z hz g hg
  obtain ⟨φ,hφ,he⟩ := hF _ (hQ.image hz) g hg
  have ht : DiskAt (𝔻 \ {a}) (Q z) φ := by
    refine ⟨hφ.center,hφ.hol,?_⟩
    intro w hw
    refine ⟨hφ.image hw,?_⟩
    intro h
    have hv : F (φ w) = g w := he hw
    rw [mem_singleton_iff.mp h] at hv
    exact ho (hv.symm ▸ hg.image hw)
  obtain ⟨ψ,hψ,hp⟩ := hL z hz _ ht
  refine ⟨ψ,hψ,?_⟩
  intro w hw
  exact (congrArg F (hp hw)).trans (he hw)

/-- The minimum here is over the larger family of disk self-maps.
The disk extremal radius instead takes a supremum over maps into Ω. -/
theorem exists_lifting_minimizer (ho : IsOpen Ω) (hs : Ω ⊆ 𝔻) (hx : x ∈ 𝔻) :
    ∃ F, DiskAt 𝔻 x F ∧ LiftsAtAllCenters Ω F ∧
      ∀ G, DiskAt 𝔻 x G → LiftsAtAllCenters Ω G → ‖deriv F 0‖ ≤ ‖deriv G 0‖ := by
  let A : Set ℝ := {r | ∃ F, DiskAt 𝔻 x F ∧ LiftsAtAllCenters Ω F ∧ r = ‖deriv F 0‖}
  have h₀ : A.Nonempty := by
    obtain ⟨f,hf,hl⟩ := disk_automorphism hx
    refine ⟨_,f,hf,?_,rfl⟩
    intro z hz g hg
    exact hl z hz g ⟨hg.center,hg.hol,fun _ hw => hs (hg.image hw)⟩
  have hb : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    exact norm_nonneg _
  obtain ⟨b,_,hbt,hb'⟩ := exists_seq_tendsto_sInf h₀ hb
  choose f hf hl he using fun n => (show ∃ G, DiskAt 𝔻 x G ∧ LiftsAtAllCenters Ω G ∧
    b n = ‖deriv G 0‖ from hb' n)
  obtain ⟨g,hg,ht,hd⟩ := disk_ultralimit isOpen_ball (Subset.rfl : 𝔻 ⊆ 𝔻)
    hx hf (Ultrafilter.of atTop)
  have hgL := lifts_of_ultralimit ho hg ht hl
  have hmin : ‖deriv g 0‖ = sInf A :=
    tendsto_nhds_unique hd.norm ((hbt.mono_left (Ultrafilter.of_le _)).congr he)
  refine ⟨g,hg,hgL,fun G hG hL => ?_⟩
  rw [hmin]
  exact csInf_le hb ⟨G,hG,hL,rfl⟩

end Levi.Transverse
