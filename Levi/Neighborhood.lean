import Levi.LineGerm
import Levi.SmoothFiniteGraph

/-!
# The neighborhood conclusion of Proposition 7.1 for adapted charts

The frame reads a slope as a point of the dual plane. Its domain consists
of the two position variables and an arbitrary finite slope. This is part
of the coordinate data, and does not select any holomorphic slope.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.Jets

variable {K : Set P} {p : P} {L : P → P}

structure SlopeFrame (A : GraphView K p) (L : P → P) where
  read : D₂ × ℂ → P
  incident : ∀ z ∈ A.e.target, ∀ v, Incident (A.e.symm z) (read (z,v))
  cont : ∀ z ∈ A.e.target, ∀ v, ContinuousAt read (z,v)
  hol : ∀ z ∈ A.e.target, ∀ v, ∀ j, read (z,v) ∈ (chart j).source →
    DifferentiableAt ℂ (chart j ∘ read) (z,v)
  cover : ∀ r > 0, ∀ᶠ x in 𝓝 p, x ∈ K →
    ∃ z ∈ ball (0:ℂ) r, ∃ t ∈ ball (0:ℝ) r,
      A.e x = (z,A.f (z,t)) ∧ read (A.e x,graphSlope A.f (z,t)) = L x

namespace SlopeFrame

variable {A : GraphView K p} (T : SlopeFrame A L)

def direction (G : D₂ → ℂ) (x : P) : P := T.read (A.e x,G (A.e x))

theorem holomorphic {G : D₂ → ℂ} {x : P} (hx : x ∈ A.e.source)
    (hG : DifferentiableAt ℂ G (A.e x)) : LineAt (T.direction G) x := by
  have ht := A.e.map_source hx
  have hv := T.incident _ ht (G (A.e x))
  rw [A.e.left_inv hx] at hv
  let l : D₂ → D₂ × ℂ := fun z => (z,G z)
  have hd : DifferentiableAt ℂ l (A.e x) := differentiableAt_id.prodMk hG
  have hh : ContinuousAt T.read ((l ∘ A.e) x) := T.cont _ ht _
  refine ⟨hv,hh.comp (hd.continuousAt.comp (A.e.continuousAt hx)),?_⟩
  intro i j hi hj
  have hs : DifferentiableAt ℂ ((chart j ∘ T.read) ∘ l) (A.e x) :=
    (T.hol _ ht _ j hj).comp (A.e x) hd
  have hs' : DifferentiableAt ℂ ((chart j ∘ T.read) ∘ l)
      ((A.e ∘ (chart i).symm) (chart i x)) := by
    rwa [Function.comp_apply,(chart i).left_inv hi]
  exact hs'.comp (chart i x) (A.forward x hx i hi)

theorem local_extension {G : D₂ → ℂ} {r δ : ℝ} (h : extendsOn A.f G r δ) :
    ∀ᶠ x in 𝓝 p, LineAt (T.direction G) x ∧ (x ∈ K → T.direction G x = L x) := by
  obtain ⟨hr,hδ,hh,hg⟩ := h
  have he : A.e p ∈ ball (0:ℂ) r ×ˢ ball (0:ℂ) δ := by
    rw [A.center]
    exact ⟨mem_ball_self hr,mem_ball_self hδ⟩
  have ho := (isOpen_ball.prod isOpen_ball).mem_nhds he
  filter_upwards [A.e.open_source.mem_nhds A.src,(A.e.continuousAt A.src).preimage_mem_nhds ho,
    T.cover r hr] with x hx hu hk
  refine ⟨T.holomorphic hx (hh.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds hu)),?_⟩
  intro hK
  obtain ⟨z,hz,t,ht,hx',hL⟩ := hk hK
  have h' : G (A.e x) = graphSlope A.f (z,t) := hx'.symm ▸ (hg z hz t ht).2
  rw [direction,h',hL]

end SlopeFrame

/-- Common uniform transition estimates for the centered family, and
the real changes of coordinates for the moving centers. The family g
has individual bounds in each fixed order, without a common growth rate. -/
structure Prepared (K : Set P) (L : P → P) where
  view : ∀ p : K, GraphView K p
  frame : ∀ p : K, SlopeFrame (view p) L
  ι : Type
  nonempty : Nonempty ι
  g : ι → ℕ → ℂ → ℂ
  R : ℝ
  centered : ContactCharts ι g R
  moving : ∀ p : K, MovingContact ι (↥(graphBox (view p).a (view p).b)) g
    (fun q => graphJet (view p).f q.val)

/-- The local Taylor sums and the resulting line field are constructed.
The conclusion is a holomorphic field of projective lines on an open
neighborhood. No foliation charts for that field are asserted here. -/
theorem Prepared.extend (A : Prepared K L) (hc : IsCompact K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ F : P → P, EqOn F L K ∧ ∀ x ∈ U, LineAt F x := by
  letI := A.nonempty
  apply glue_lines hc A.view
  intro p
  obtain ⟨r,δ,h⟩ := (A.view p).graph.from_real_charts A.centered (A.moving p)
  exact ⟨_,(A.frame p).local_extension h⟩

end Levi.CP2
