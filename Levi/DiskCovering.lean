import Levi.SheetCovering
import Levi.DiskSheets
import Levi.CoveringDisks

/-!
# Uniformization by a holomorphic covering of the chosen component

The source is the unit disk. For disconnected targets the codomain of
the bundled covering map is the connected component of the prescribed
center. Onto this component the map is an unramified holomorphic covering.
-/

noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1

variable {Ω : Set ℂ} {x : ℂ} {F : ℂ → ℂ}

theorem DiskAt.covering_of_lifts (h : DiskAt Ω x F) (hl : LiftsAtAllCenters Ω F)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) :
    IsCoveringMap (fun z : ↥𝔻 => (⟨F z,h.image z.property⟩ : ↥Ω)) := by
  classical
  let p : ↥𝔻 → ↥Ω := fun z => ⟨F z,h.image z.property⟩
  have hp : Continuous p := (continuousOn_iff_continuous_restrict.mp h.hol.continuousOn).subtype_mk _
  have hi (z : ↥𝔻) : ∃ W ∈ 𝓝 z, InjOn p W := by
    have hz := isOpen_ball.mem_nhds z.property
    have hs : HasStrictDerivAt F (deriv F z) z :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (by
          filter_upwards [hz] with w hw
          exact (h.hol.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
        ((h.hol.deriv isOpen_ball).continuousOn.continuousAt hz)
    have hn := hl.noncritical h.hol ho z.property (h.image z.property)
    let u := hs.localInverse F (deriv F z) z hn
    have hv : ∀ᶠ w in 𝓝 z.val, u (F w) = w := (hs.hasStrictFDerivAt_equiv hn).eventually_left_inverse
    refine ⟨{w : ↥𝔻 | u (F w.val) = w.val},
      continuousAt_subtype_val.preimage_mem_nhds hv,?_⟩
    intro v hv' w hw' he
    have he' : F v = F w := congrArg Subtype.val he
    exact Subtype.ext ((show u (F v) = v.val from hv').symm.trans
      ((congrArg u he').trans hw'))
  have h0 : x ∈ Ω := h.center ▸ h.image (mem_ball_self one_pos)
  intro a
  have ha : ∃ z, p z = a := by
    have hem := hc.subset_connectedComponentIn h0 (Subset.rfl : Ω ⊆ Ω) a.property
    rw [← h.image_of_lifts hl ho] at hem
    obtain ⟨z,hz,he⟩ := hem
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds a.property)
  let U : Set (↥Ω) := Subtype.val ⁻¹' ball a.val r
  have hu : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have hU : IsPreconnected U := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have hsub' : ball a.val r ⊆ range (@Subtype.val ℂ (· ∈ Ω)) := by
      simpa only [Subtype.range_val] using hsub
    unfold U
    rw [image_preimage_eq_of_subset hsub']
    exact (convex_ball _ _).isPreconnected
  apply evenlyCovered_of_sections hp hi ha hu (mem_ball_self hr) hU
  intro z hz
  obtain ⟨s,hm,hd,he,hs⟩ := hl.sheet hr hsub z.property (show F z ∈ ball a.val r from hz)
  let σ (t : ↥Ω) : ↥𝔻 := if ht : t.val ∈ ball a.val r then ⟨s t.val,hm ht⟩ else z
  have hσ (t : ↥Ω) (ht : t ∈ U) : (σ t).val = s t.val := by
    simp only [σ,dif_pos (show t.val ∈ ball a.val r from ht)]
  refine ⟨σ,?_,fun y hy => Subtype.ext ((congrArg F (hσ y hy)).trans (he _ hy)),
    Subtype.ext ((hσ _ hz).trans hs)⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have hy' : ContinuousAt (s ∘ Subtype.val) y :=
    (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds (show y.val ∈ ball a.val r from hy))).comp
      continuousAt_subtype_val
  apply hy'.congr
  filter_upwards [hu.mem_nhds hy] with t ht
  exact (hσ _ ht).symm

/-- A disk covering can only cover the whole open set if the set is
preconnected, since the disk is connected and the covering is onto. -/
theorem DiskAt.preconnected_of_covering (h : DiskAt Ω x F)
    (hc : IsCoveringMap (fun z : ↥𝔻 => (⟨F z,h.image z.property⟩ : ↥Ω))) :
    IsPreconnected Ω := by
  letI : Nonempty (↥𝔻) := ⟨⟨0,mem_ball_self one_pos⟩⟩
  have hs := covering_surjective_of_nonempty hc
  have he : F '' 𝔻 = Ω := by
    refine Subset.antisymm h.image.image_subset ?_
    intro y hy
    obtain ⟨z,hz⟩ := hs ⟨y,hy⟩
    exact ⟨z,z.property,congrArg Subtype.val hz⟩
  exact he ▸ (convex_ball (0:ℂ) 1).isPreconnected.image F h.hol.continuousOn

theorem covering_disk_of_preconnected (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hx : x ∈ Ω) :
    ∃ F : ℂ → ℂ, ∃ h : DiskAt Ω x F, (∀ z ∈ 𝔻, deriv F z ≠ 0) ∧
      IsCoveringMap (fun z : ↥𝔻 => (⟨F z,h.image z.property⟩ : ↥Ω)) := by
  obtain ⟨F,h,hl,_⟩ := uniformizedAt_of_bounded ho hb hx
  exact ⟨F,h,fun _ hz => hl.noncritical h.hol ho hz (h.image hz),h.covering_of_lifts hl ho hc⟩

/-- The usual uniformization statement, with no connectedness assumption
on the original bounded open subset of the plane. -/
theorem covering_disk_of_bounded (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hx : x ∈ Ω) :
    ∃ F : ℂ → ℂ, ∃ h : DiskAt (connectedComponentIn Ω x) x F,
      (∀ z ∈ 𝔻, deriv F z ≠ 0) ∧
      IsCoveringMap (fun z : ↥𝔻 =>
        (⟨F z,h.image z.property⟩ : ↥(connectedComponentIn Ω x))) :=
  covering_disk_of_preconnected ho.connectedComponentIn
    (hb.subset (connectedComponentIn_subset _ _)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hx)

end Levi.Transverse
