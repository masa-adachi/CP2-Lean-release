import Levi.OverlapGradient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Analytic disk lifting from a holomorphic covering

The domain of a test disk is convex and hence simply connected.
Covering space theory gives a continuous lift with any chosen initial
value above the center. The inverse function theorem implies that this
lift is holomorphic at each point of the disk.
-/

noncomputable section
namespace Levi.Transverse
open Filter Topology Set Metric

local notation "𝔻" => ball (0:ℂ) 1
variable {Ω : Set ℂ} {x : ℂ} {F : ℂ → ℂ}

/-- Continuous lifts through an unramified holomorphic disk are holomorphic. -/
theorem DiskAt.hol_of_continuous_lift (h : DiskAt Ω x F)
    (hn : ∀ z ∈ 𝔻, deriv F z ≠ 0) {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g 𝔻) (hc : ContinuousOn φ 𝔻)
    (hm : MapsTo φ 𝔻 𝔻) (he : EqOn (F ∘ φ) g 𝔻) :
    DifferentiableOn ℂ φ 𝔻 := by
  intro z hz
  have hz' := isOpen_ball.mem_nhds hz
  have hy := isOpen_ball.mem_nhds (hm hz)
  have hs : HasStrictDerivAt F (deriv F (φ z)) (φ z) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by
        filter_upwards [hy] with y hy'
        exact (h.hol.differentiableAt (isOpen_ball.mem_nhds hy')).hasDerivAt)
      ((h.hol.deriv isOpen_ball).continuousOn.continuousAt hy)
  have hne := hn _ (hm hz)
  let u := hs.localInverse F (deriv F (φ z)) (φ z) hne
  have hu : DifferentiableAt ℂ u (F (φ z)) := (hs.to_localInverse hne).hasDerivAt.differentiableAt
  have hi : ∀ᶠ w in 𝓝 (φ z), u (F w) = w :=
    (hs.hasStrictFDerivAt_equiv hne).eventually_left_inverse
  rw [show F (φ z) = g z from he hz] at hu
  apply DifferentiableAt.differentiableWithinAt
  apply (hu.comp z (hg.differentiableAt hz')).congr_of_eventuallyEq
  filter_upwards [hz',(hc.continuousAt hz').tendsto.eventually hi] with w hw hw'
  exact hw'.symm.trans (congrArg u (he hw))

theorem DiskAt.lifts_of_covering (h : DiskAt Ω x F)
    (hn : ∀ z ∈ 𝔻, deriv F z ≠ 0)
    (hc : IsCoveringMap (fun z : ↥𝔻 => (⟨F z,h.image z.property⟩ : ↥Ω))) :
    LiftsAtAllCenters Ω F := by
  classical
  intro a ha g hg
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  letI : ContractibleSpace (↥𝔻) := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,h0⟩
  letI : LocPathConnectedSpace (↥𝔻) := isOpen_ball.locPathConnectedSpace
  let G : C(↥𝔻, ↥Ω) := ⟨fun z => ⟨g z,hg.image z.property⟩,
    hg.hol.continuousOn.restrict_mapsTo hg.image⟩
  obtain ⟨ψ,⟨hψ,hψ'⟩,_⟩ := hc.existsUnique_continuousMap_lifts G ⟨0,h0⟩ ⟨a,ha⟩
    (Subtype.ext hg.center.symm)
  let φ : ℂ → ℂ := fun z => if hz : z ∈ 𝔻 then (ψ ⟨z,hz⟩).val else 0
  have hv (z : ℂ) (hz : z ∈ 𝔻) : φ z = (ψ ⟨z,hz⟩).val := dif_pos hz
  have hφ : ContinuousOn φ 𝔻 := by
    apply continuousOn_iff_continuous_restrict.mpr
    rw [show (𝔻).restrict φ = fun z => (ψ z).val from funext fun z => hv _ z.property]
    exact continuous_subtype_val.comp ψ.continuous
  have hm : MapsTo φ 𝔻 𝔻 := by
    intro z hz
    rw [hv z hz]
    exact (ψ ⟨z,hz⟩).property
  have he : EqOn (F ∘ φ) g 𝔻 := by
    intro z hz
    rw [Function.comp_apply,hv z hz]
    exact congrArg Subtype.val (congrFun hψ' ⟨z,hz⟩)
  exact ⟨φ,⟨(hv 0 h0).trans (congrArg Subtype.val hψ),
    h.hol_of_continuous_lift hn hg.hol hφ hm he,hm⟩,he⟩

/-- A centered unramified holomorphic covering supplies the disk hypothesis
used in the curvature equation and the normalized gradient estimate. -/
theorem DiskAt.uniformized_of_covering (h : DiskAt Ω x F)
    (hn : ∀ z ∈ 𝔻, deriv F z ≠ 0)
    (hc : IsCoveringMap (fun z : ↥𝔻 => (⟨F z,h.image z.property⟩ : ↥Ω))) :
    UniformizedAt Ω x :=
  ⟨F,h,h.lifts_of_covering hn hc,hn 0 (mem_ball_self one_pos)⟩

end Levi.Transverse
