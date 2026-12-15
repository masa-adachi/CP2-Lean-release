import Levi.Uniformization
import Levi.DiskCurvature

/-!
# Bounded open plane targets

Rescaling gives the disk lifting formulation for every bounded open plane
set, and in particular smoothness and the scalar curvature equation of the
extremal density on every component.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1
variable {Ω : Set ℂ} {x : ℂ}

theorem uniformizedAt_of_bounded (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hx : x ∈ Ω) : UniformizedAt Ω x := by
  obtain ⟨r,hr⟩ := hb.subset_ball (0:ℂ)
  have hpos := (norm_nonneg x).trans_lt (mem_ball_zero_iff.mp (hr hx))
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let U := (fun z => z * (r:ℂ)) ⁻¹' Ω
  have hU : IsOpen U := ho.preimage (continuous_id.mul continuous_const)
  have hsub : U ⊆ 𝔻 := by
    intro z hz
    have hm : ‖z * (r:ℂ)‖ < r := mem_ball_zero_iff.mp (hr hz)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at hm
    exact mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_right (hm.trans_eq (one_mul r).symm) hpos.le)
  have hx' : x / (r:ℂ) ∈ U := by simpa [U,hn] using hx
  obtain ⟨f,hf,hl,_⟩ := uniformizedAt_of_subset_disk hU hsub hx'
  let F := fun z => f z * (r:ℂ)
  have hF : DiskAt Ω x F :=
    ⟨by simp [F,hf.center,hn],hf.hol.mul_const _,fun _ hz => hf.image hz⟩
  have hL : LiftsAtAllCenters Ω F := by
    intro a ha g hg
    have ht : DiskAt U (f a) (fun z => g z / (r:ℂ)) := by
      refine ⟨by simp [hg.center,F,hn],hg.hol.div_const _,?_⟩
      intro t ht
      simpa [U,hn] using hg.image ht
    obtain ⟨φ,hφ,he⟩ := hl a ha _ ht
    refine ⟨φ,hφ,fun z hz => ?_⟩
    exact (eq_div_iff hn).mp (he hz)
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  exact ⟨F,hF,hL,hL.noncritical hF.hol ho h0 (hF.image h0)⟩

open scoped ContDiff

theorem log_density_of_bounded (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hx : x ∈ Ω) :
    0 < diskDensity Ω x ∧ ContDiffAt ℝ ∞ (fun z => Real.log (diskDensity Ω z)) x ∧
    planarLap (fun z => Real.log (diskDensity Ω z)) x = diskDensity Ω x ^ 2 :=
  (uniformizedAt_of_bounded ho hb hx).log_density

end Levi.Transverse
