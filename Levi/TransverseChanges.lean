import Levi.ManuscriptA
import Levi.OverlapGradient
import Levi.DensityContinuous

/-!
# Deleting the transverse trace commutes with recentering

On a neighborhood of an intersection point we construct a simultaneous
change of the two transverse coordinates. The two open domains and the
inverse identities are consequences of the first-integral charts. No
holonomy invariance of the extremal density is assumed.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology Metric Levi.FlowBox Levi.Transverse
variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i j : I}

def offTrace (B : Boxes P I) (K : Set P) (i : I) : Set ℂ :=
  ball (0:ℂ) 1 \ B.atlas.trace K i

theorem offTrace_iff (hK : B.atlas.Saturated K) (hi : x ∈ (B.e i).source) :
    B.t i x ∈ offTrace B K i ↔ x ∈ Kᶜ := by
  have ht := (B.e i).map_source hi
  rw [B.target] at ht
  constructor
  · exact fun h hk => h.2 ⟨x,⟨hi,hk⟩,rfl⟩
  · intro hk
    refine ⟨ht.2,?_⟩
    rintro ⟨y,⟨hy,hyK⟩,he⟩
    exact hk (hK hyK (B.atlas.step_leaf ⟨i,hy,hi,he⟩))

theorem offTrace_tendsto (hK : B.atlas.Saturated K) (hi : x ∈ (B.e i).source) :
    Tendsto (B.t i) (𝓝[Kᶜ] x) (𝓝[offTrace B K i] (B.t i x)) := by
  have ht : ContinuousAt (B.t i) x := (B.e i |>.continuousAt hi).snd
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.continuousWithinAt,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((B.e i).open_source.mem_nhds hi)] with y hy hy'
  exact (offTrace_iff hK hy').mpr hy

theorem offTrace_bounded {p : ℂ} (hp : p ∈ B.atlas.trace K i) :
    offTrace B K i ⊆ ball p 2 := by
  have hd : p ∈ ball (0:ℂ) 1 := by
    rw [← trace_disk B i]
    obtain ⟨u,⟨hu,_⟩,rfl⟩ := hp
    exact ⟨u,⟨hu,mem_univ _⟩,rfl⟩
  intro z hz
  exact mem_ball.mpr ((dist_triangle z 0 p).trans_lt (by
    rw [dist_comm (0:ℂ) p]
    linarith [mem_ball.mp hd,mem_ball.mp hz.1]))

theorem offTrace_density_top (hK : B.atlas.Witness K) (hx : x ∈ K)
    (hi : x ∈ (B.e i).source) :
    Tendsto (fun y => diskDensity (offTrace B K i) (B.t i y)) (𝓝[Kᶜ] x) atTop := by
  have hp : B.t i x ∈ B.atlas.trace K i := ⟨x,⟨hi,hx⟩,rfl⟩
  exact (diskDensity_blowup (transverse_open_of_witness hK i)
    (show B.t i x ∉ offTrace B K i from fun h => h.2 hp)
    (offTrace_bounded hp)).comp (offTrace_tendsto hK.saturated hi)

structure Transition (B : Boxes P I) (K : Set P) (i j : I) (x : P) where
  G : ℂ → ℂ
  H : ℂ → ℂ
  U : Set ℂ
  V : Set ℂ
  atU : B.t i x ∈ U
  atV : B.t j x ∈ V
  openU : IsOpen U
  openV : IsOpen V
  hol : AnalyticOnNhd ℂ G U
  invhol : AnalyticOnNhd ℂ H V
  nonzero : ∀ t ∈ U, deriv G t ≠ 0
  maps : MapsTo G U V
  back : MapsTo H V U
  left : LeftInvOn H G U
  right : RightInvOn H G V
  compat : ∀ t ∈ U, G t ∈ offTrace B K j ↔ t ∈ offTrace B K i
  coord : ∀ᶠ y in 𝓝 x, B.t j y = G (B.t i y)

private theorem one_side (hK : B.atlas.Saturated K)
    (hi : x ∈ (B.e i).source) (hj : x ∈ (B.e j).source)
    {G H : ℂ → ℂ} (hg : AnalyticAt ℂ G (B.t i x))
    (eg : ∀ᶠ y in 𝓝 x, B.t j y = G (B.t i y))
    (eh : ∀ᶠ y in 𝓝 x, B.t i y = H (B.t j y)) :
    ∃ U ∈ 𝓝 (B.t i x), IsOpen U ∧ AnalyticOnNhd ℂ G U ∧ LeftInvOn H G U ∧
      ∀ t ∈ U, G t ∈ offTrace B K j ↔ t ∈ offTrace B K i := by
  have hc : ∀ᶠ t in 𝓝 (B.t i x), H (G t) = t ∧
      (G t ∈ offTrace B K j ↔ t ∈ offTrace B K i) := by
    rw [← B.t_nhds hi,eventually_map]
    filter_upwards [eg,eh,(B.e i).open_source.mem_nhds hi,
      (B.e j).open_source.mem_nhds hj] with y hy hy' hi' hj'
    rw [← hy,offTrace_iff hK hj',offTrace_iff hK hi']
    exact ⟨hy'.symm,Iff.rfl⟩
  obtain ⟨U,hs,ho,hu⟩ := _root_.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hc)
  exact ⟨U,ho.mem_nhds hu,ho,fun t ht => (hs t ht).1,fun t ht => (hs t ht).2.1,
    fun t ht => (hs t ht).2.2⟩

theorem transition_exists (hK : B.atlas.Saturated K) (hi : x ∈ (B.e i).source)
    (hj : x ∈ (B.e j).source) : Nonempty (Transition B K i j x) := by
  obtain ⟨G,hg,eg⟩ := B.firstIntegral i j x hi hj
  obtain ⟨H,hh,eh⟩ := B.firstIntegral j i x hj hi
  obtain ⟨U,hu,ho,ha,hl,he⟩ := one_side hK hi hj hg eg eh
  obtain ⟨V,hv,hv',hb,hr,_⟩ := one_side hK hj hi hh eh eg
  refine ⟨⟨G,H,U ∩ G ⁻¹' V,V ∩ H ⁻¹' U,
    ⟨mem_of_mem_nhds hu,?_⟩,⟨mem_of_mem_nhds hv,?_⟩,
    ha.continuousOn.isOpen_inter_preimage ho hv',hb.continuousOn.isOpen_inter_preimage hv' ho,
    fun t ht => ha t ht.1,fun t ht => hb t ht.1,?_,?_,?_,
    fun _ ht => hl ht.1,fun _ ht => hr ht.1,fun t ht => he t ht.1,eg⟩⟩
  · change G (B.t i x) ∈ V
    rw [← show B.t j x = G (B.t i x) from eg.self_of_nhds]
    exact mem_of_mem_nhds hv
  · change H (B.t j x) ∈ U
    rw [← show B.t i x = H (B.t j x) from eh.self_of_nhds]
    exact mem_of_mem_nhds hu
  · intro t ht
    have heq : (H ∘ G) =ᶠ[𝓝 t] id := Eventually.mono (ho.mem_nhds ht.1 : ∀ᶠ y in 𝓝 t, y ∈ U)
      fun _ hy => hl hy
    have hei := ((hb _ ht.2).differentiableAt.hasDerivAt.comp t
      (ha t ht.1).differentiableAt.hasDerivAt).unique
        ((hasDerivAt_id t).congr_of_eventuallyEq heq)
    intro hn
    simp [hn] at hei
  · intro t ht
    exact ⟨ht.2,show H (G t) ∈ U by rw [hl ht.1]; exact ht.1⟩
  · intro t ht
    exact ⟨ht.2,show G (H t) ∈ V by rw [hr ht.1]; exact ht.1⟩

namespace Transition
variable (A : Transition B K i j x)

def logRatio (z : ℂ) :=
  Real.log (diskDensity (offTrace B K j) (A.G z) * ‖deriv A.G z‖ / diskDensity (offTrace B K i) z)

theorem to_target : MapsTo A.G (offTrace B K i ∩ A.U) (offTrace B K j ∩ A.V) :=
  fun _ h => ⟨(A.compat _ h.2).mpr h.1,A.maps h.2⟩

theorem to_source : MapsTo A.H (offTrace B K j ∩ A.V) (offTrace B K i ∩ A.U) := by
  intro z hz
  refine ⟨(A.compat _ (A.back hz.2)).mp ?_,A.back hz.2⟩
  rw [A.right hz.2]; exact hz.1

theorem log_limit (hK : B.atlas.Witness K) {z : ℂ} (hz : z ∈ A.U)
    (hs : z ∈ ball (0:ℂ) 1) (ht : z ∉ offTrace B K i)
    (hs' : A.G z ∈ ball (0:ℂ) 1) :
    Tendsto A.logRatio (𝓝[offTrace B K i] z) (𝓝 0) := by
  have h₁ : z ∈ B.atlas.trace K i := by_contra fun h => ht ⟨hs,h⟩
  have h₂ := mt (A.compat _ hz).mp ht
  have h₃ : A.G z ∈ B.atlas.trace K j := by_contra fun h => h₂ ⟨hs',h⟩
  exact disk_overlap_log (transverse_open_of_witness hK i) ht (offTrace_bounded h₁)
    (transverse_open_of_witness hK j) h₂ (offTrace_bounded h₃)
    (A.openU.mem_nhds hz) (A.openV.mem_nhds (A.maps hz)) (A.hol _ hz).continuousAt
    (fun w hw => (A.hol w hw.2).differentiableAt.differentiableWithinAt) A.to_target
    (fun w hw => (A.invhol w hw.2).differentiableAt.differentiableWithinAt) A.to_source
    (fun _ h => A.left h.2)

end Transition
end Levi.CP2
