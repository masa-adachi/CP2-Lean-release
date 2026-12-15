import Levi.LocalSlope
import Levi.GermGlue
import Levi.Smooth

/-!
# Projective conormal directions near the smooth hypersurface

A line in the projective tangent plane is encoded by a point of the dual
projective plane incident to the base point. All charts of the dual plane
use the same coordinates as those of the original plane.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets

abbrev D₂ := ℂ × ℂ

def Incident (p q : P) : Prop :=
  ∀ u v : Vec, u ≠ 0 → v ≠ 0 → point u = p → point v = q → ∑ j, v j * u j = 0

def LineAt (L : P → P) (x : P) : Prop :=
  Incident x (L x) ∧ ContinuousAt L x ∧ ∀ i j, x ∈ (chart i).source → L x ∈ (chart j).source →
    DifferentiableAt ℂ (chart j ∘ L ∘ (chart i).symm) (chart i x)

variable {K : Set P} {p : P} {L M : P → P}

theorem LineAt.congr (h : LineAt L p) (e : M =ᶠ[𝓝 p] L) : LineAt M p := by
  refine ⟨by rw [e.eq_of_nhds]; exact h.1,h.2.1.congr e.symm,?_⟩
  intro i j hi hj
  rw [e.eq_of_nhds] at hj
  have ht := ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto
  rw [(chart i).left_inv hi] at ht
  apply (h.2.2 i j hi hj).congr_of_eventuallyEq
  exact (ht.eventually e).mono (fun _ he => congrArg (chart j) he)

/-- A centered graph chart. For uniqueness one only uses inclusion
of the parameterized graph, not that it exhausts a neighborhood in K. -/
structure GraphView (K : Set P) (p : P) where
  e : PartialHomeomorph P D₂
  src : p ∈ e.source
  center : e p = 0
  forward : ∀ x ∈ e.source, ∀ i, x ∈ (chart i).source →
    DifferentiableAt ℂ (e ∘ (chart i).symm) (chart i x)
  inv : ∀ z ∈ e.target, ∀ i, e.symm z ∈ (chart i).source →
    DifferentiableAt ℂ (chart i ∘ e.symm) z
  a : ℝ
  b : ℝ
  f : ℂ × ℝ → ℂ
  graph : Graph f a b
  inside : ∀ᶠ q : ℂ × ℝ in 𝓝 0, e.symm (q.1,f q) ∈ K

namespace GraphView
variable (A : GraphView K p)

theorem target : (0 : D₂) ∈ A.e.target := A.center ▸ A.e.map_source A.src

theorem back : A.e.symm 0 = p := by rw [← A.center,A.e.left_inv A.src]

theorem tends : Tendsto A.e.symm (𝓝 0) (𝓝 p) := by
  simpa only [A.back] using (A.e.continuousAt_symm A.target).tendsto

theorem local_hol {z : D₂} (hz : z ∈ A.e.target) (h : LineAt L (A.e.symm z))
    {j : Fin 3} (hj : L (A.e.symm z) ∈ (chart j).source) :
    DifferentiableAt ℂ (chart j ∘ L ∘ A.e.symm) z := by
  obtain ⟨i,hi⟩ := chart_cover (A.e.symm z)
  have ht := (A.e.continuousAt_symm hz).preimage_mem_nhds ((chart i).open_source.mem_nhds hi)
  apply ((h.2.2 i j hi hj).comp z (A.inv z hz i hi)).congr_of_eventuallyEq
  filter_upwards [ht] with u hu
  simp only [Function.comp_apply,(chart i).left_inv (show A.e.symm u ∈ _ from hu)]

include A in
theorem unique (hp : p ∈ K) (hl : ∀ᶠ x in 𝓝 p, LineAt L x)
    (hm : ∀ᶠ x in 𝓝 p, LineAt M x) (he : ∀ᶠ x in 𝓝 p, x ∈ K → L x = M x) :
    L =ᶠ[𝓝 p] M := by
  obtain ⟨j,hj⟩ := chart_cover (L p)
  have hj' : M p ∈ (chart j).source := by rwa [← he.self_of_nhds hp]
  have jl := hl.self_of_nhds.2.1.preimage_mem_nhds ((chart j).open_source.mem_nhds hj)
  have jm := hm.self_of_nhds.2.1.preimage_mem_nhds ((chart j).open_source.mem_nhds hj')
  have eg : (chart j ∘ L ∘ A.e.symm) =ᶠ[𝓝 0] (chart j ∘ M ∘ A.e.symm) := by
    apply A.graph.eq_germ
    · filter_upwards [A.e.open_target.mem_nhds A.target,A.tends.eventually hl,
        A.tends.eventually jl] with z hz hl' hj₀
      exact A.local_hol hz hl' hj₀
    · filter_upwards [A.e.open_target.mem_nhds A.target,A.tends.eventually hm,
        A.tends.eventually jm] with z hz hm' hj₀
      exact A.local_hol hz hm' hj₀
    · have hf : ContinuousAt A.f 0 := A.graph.smooth.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self A.graph.ha,mem_ball_self A.graph.hb⟩)
      have h0 : A.f 0 = 0 := A.graph.central _ (mem_ball_self A.graph.ha)
      have ht : Tendsto (fun q : ℂ × ℝ => (q.1,A.f q)) (𝓝 0) (𝓝 0) := by
        simpa only [h0,Prod.fst_zero,Prod.mk_zero_zero] using
          (continuousAt_fst.prodMk hf).tendsto
      filter_upwards [A.inside,ht.eventually (A.tends.eventually he)] with q hq hq'
      exact congrArg (chart j) (hq' hq)
  have hte := (A.e.continuousAt A.src).tendsto
  rw [A.center] at hte
  filter_upwards [hte.eventually eg,jl,jm,A.e.open_source.mem_nhds A.src] with x hx hl' hm' hx'
  apply (chart j).injOn hl' hm'
  simpa only [Function.comp_apply, A.e.left_inv hx'] using hx

end GraphView

/-- Gluing local holomorphic conormals, including the shrinking step. -/
theorem glue_lines (hc : IsCompact K) (A : ∀ p : K, GraphView K p)
    (h : ∀ p : K, ∃ F : P → P, ∀ᶠ x in 𝓝 p.val, LineAt F x ∧ (x ∈ K → F x = L x)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ F : P → P, EqOn F L K ∧ ∀ x ∈ U, LineAt F x := by
  classical
  haveI : Nonempty P := ⟨point 0⟩
  choose f hf using h
  choose V hv ho hx using fun i => _root_.eventually_nhds_iff.mp (hf i)
  have hi (p : P) (hp : p ∈ K) (i j : K) (u : p ∈ V i) (v : p ∈ V j) :
      f i =ᶠ[𝓝 p] f j := by
    have h₁ := (ho i).mem_nhds u
    have h₂ := (ho j).mem_nhds v
    apply (A ⟨p,hp⟩).unique hp
    · filter_upwards [h₁] with y hy
      exact (hv i y hy).1
    · filter_upwards [h₂] with y hy
      exact (hv j y hy).1
    · filter_upwards [h₁,h₂] with y hy hz hy'
      exact ((hv i y hy).2 hy').trans ((hv j y hz).2 hy').symm
  obtain ⟨U,hU,hs,G,hG⟩ := Levi.glue_near_compact hc f V (fun i => (ho i).mem_nhds (hx i)) hi
  refine ⟨U,hU,hs,G,?_,?_⟩
  · intro x hX
    obtain ⟨i,hi',he⟩ := hG x (hs hX)
    exact he.eq_of_nhds.trans ((hv i x hi').2 hX)
  · intro x hX
    obtain ⟨i,hi',he⟩ := hG x hX
    exact (hv i x hi').1.congr he

end Levi.CP2
