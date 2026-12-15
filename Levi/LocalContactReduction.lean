import Levi.ContactReduction

/-!
# Localizing the moving-center estimates in §7

The graph view and slope frame are data at a germ. The estimate (7.8)
only needs to be deduced on a smaller graph box, with its size allowed
to depend on the view. The unitary family used for (7.7) remains common.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Metric Topology Levi.Jets

variable {K : Set P} {p : P} {L : P → P} {r : ℝ}

/-- Restrict the graph parameter domain, preserving the chart and the
function itself. In particular, the transverse jets stay unchanged. -/
def GraphView.smaller (A : GraphView K p) (hr : 0 < r) (ha : r < A.a) (hb : r < A.b) :
    GraphView K p where
  e := A.e
  src := A.src
  center := A.center
  forward := A.forward
  inv := A.inv
  a := r
  b := r
  f := A.f
  graph :=
    { ha := hr
      hb := hr
      smooth := A.graph.smooth.mono fun _ h =>
        ⟨ball_subset_ball ha.le h.1,ball_subset_ball hb.le h.2⟩
      hol := fun t ht => (A.graph.hol t (ball_subset_ball hb.le ht)).mono (ball_subset_ball ha.le)
      central := fun z hz => A.graph.central z (ball_subset_ball ha.le hz)
      regular := fun z hz t ht =>
        A.graph.regular z (ball_subset_ball ha.le hz) t (ball_subset_ball hb.le ht) }
  inside := A.inside

def SlopeFrame.smaller {A : GraphView K p} (S : SlopeFrame A L)
    (hr : 0 < r) (ha : r < A.a) (hb : r < A.b) :
    SlopeFrame (A.smaller hr ha hb) L :=
  ⟨S.read,S.incident,S.cont,S.hol,S.cover⟩

/-- There is room to shrink to a closed graph box that lies wholly in
the chart and parameterizes points in K. This uses the germ inclusion. -/
theorem GraphView.inner_box (A : GraphView K p) :
    ∃ r > 0, r < A.a ∧ r < A.b ∧
    ∀ q ∈ closedBall (0:ℂ × ℝ) r, (q.1,A.f q) ∈ A.e.target ∧ A.e.symm (q.1,A.f q) ∈ K := by
  have h₁ : (0 : ℂ) ∈ ball (0:ℂ) A.a := mem_ball_self A.graph.ha
  have h₂ : (0 : ℝ) ∈ ball (0:ℝ) A.b := mem_ball_self A.graph.hb
  have h0 : (0:ℂ × ℝ) ∈ graphBox A.a A.b := ⟨h₁,h₂⟩
  have hc : ContinuousAt (fun q : ℂ × ℝ => (q.1,A.f q)) 0 :=
    continuousAt_fst.prodMk (A.graph.smooth.continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds h0))
  have ht : ((0:ℂ),A.f (0:ℂ × ℝ)) ∈ A.e.target := by
    change ((0:ℂ),A.f (0,0)) ∈ A.e.target
    rw [A.graph.central _ h₁]
    exact A.target
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hc.preimage_mem_nhds (A.e.open_target.mem_nhds ht)) A.inside)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (lt_min A.graph.ha A.graph.hb) hδ)
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  exact ⟨s,hs,(lt_min_iff.mp hs₁).1,(lt_min_iff.mp hs₁).2,fun _ hq =>
    hsub (closedBall_subset_closedBall hs₂.le hq)⟩

namespace Manuscript

/-- In the second estimate the compactness margin of a graph box can be
chosen separately at each base point. Only the centered atlas uses a
common radius. -/
def LocalContactInput : Prop :=
  ∀ (K : Set P) (h : SmoothLeviFlat K),
    ∃ ι : Type, Nonempty ι ∧ ∃ (g : ι → ℕ → ℂ → ℂ) (R : ℝ),
      Nonempty (ContactCharts ι g R) ∧
        ∀ p : K, ∃ r > 0, r < (chosenView h p).a ∧ r < (chosenView h p).b ∧
          Nonempty (MovingContact ι (↥(graphBox r r)) g
            (fun q => graphJet (chosenView h p).f q.val))

theorem local_contact_of_contact (ct : ContactInput) : LocalContactInput := by
  intro K h
  obtain ⟨ι,hι,g,R,C,M⟩ := ct K h
  refine ⟨ι,hι,g,R,C,?_⟩
  intro p
  obtain ⟨r,hr,ha,hb,_⟩ := (chosenView h p).inner_box
  obtain ⟨H⟩ := M p
  refine ⟨r,hr,ha,hb,⟨⟨H.d,H.M,H.m,H.hd,H.hM,H.hm,?_⟩⟩⟩
  intro q
  exact H.change ⟨q.val,ball_subset_ball ha.le q.property.1,ball_subset_ball hb.le q.property.2⟩

theorem preparation_of_local_contact (ct : LocalContactInput) : Preparation := by
  intro K h
  obtain ⟨ι,hι,g,R,⟨C⟩,M⟩ := ct K h
  choose r hr ha hb hm using M
  exact ⟨chosenConormal h,chosenConormal_carries h,
    ⟨⟨fun p => (chosenView h p).smaller (hr p) (ha p) (hb p),
      fun p => (chosenFrame h p).smaller (hr p) (ha p) (hb p),
      ι,hι,g,R,C,fun p => Classical.choice (hm p)⟩⟩⟩

theorem extension_of_local_contact (ct : LocalContactInput) (g : Globalization)
    (hm : SmoothLeviFlat K) : Extends K :=
  extension_of_steps (preparation_of_local_contact ct) g hm

end Manuscript
end Levi.CP2
