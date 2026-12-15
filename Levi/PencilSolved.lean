import Levi.PencilPullback
import Levi.PencilOrdinaryBoundary
import Levi.PencilReference
import Levi.PencilCuts

/-!
# The reduced logarithm on the ordinary fibers

Select two bounded charts on each ordinary fiber, solve on both and
transport back by the degree-dependent frame. The choice between charts
is locally constant along a fiber. Regularity in the base direction is a
separate issue and is not used to prove the fiber equation.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set
open scoped Classical

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec} {t : ℂ}

theorem OmittedCharts.straight (D : OmittedCharts (recenter M v w u) t)
    (hc : GenericCenter F M v w u) (h : RealBoxes F M)
    (hr : ∀ x (hx : x ≠ 0), Levi.CP2.mk x hx ∈ M → F.A x ≠ 0)
    (ht : t ∉ badParameters (centeredForm F v w u) (recenter M v w u))
    (i : Bool) : StraightBoundary (D.D i) := by
  intro s hs
  have hm := (D.boundary i s hs).self_of_nhds.mp hs
  have hs' : s ≠ 0 := by
    intro he
    simp only [omittedPoint,omittedLift,he,zero_smul,zero_add] at hm
    have hm' := (hc.normalized.mem_recenter (x := ![0,0,1])
      (nonzero_of_coord (i := 2) one_ne_zero)).mp hm
    exact hc.outside (by simpa [centeredMap_apply] using hm')
  rw [omittedPoint_inverse t _ hs'] at hm
  have hne : (centeredForm F v w u).A ![t,1,s⁻¹ + D.a i] 2 ≠ 0 :=
    fun hz => ht (.inr ⟨(t,s⁻¹+D.a i),⟨hm,hz⟩,rfl⟩)
  obtain ⟨f,hf,hn,he⟩ := h.affine_boundary hr hc.normalized hm hne
  let g (z : ℂ) := z⁻¹ + D.a i
  have hg : AnalyticAt ℂ g s := (analyticAt_id.inv hs').add analyticAt_const
  have hn' : deriv g s ≠ 0 := by
    rw [(((hasDerivAt_id' s).inv hs').add_const (D.a i)).deriv]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hs')
  refine ⟨f ∘ g,hf.comp (f := g) hg,?_,?_⟩
  · exact (deriv_comp s hf.differentiableAt hg.differentiableAt).symm ▸ mul_ne_zero hn hn'
  · filter_upwards [D.boundary i s hs,continuousAt_id.eventually_ne hs',
      hg.continuousAt.eventually he] with r hr hr' hr''
    rw [hr,omittedPoint_inverse t _ (show r ≠ 0 from hr')]
    exact hr''

/-- The boundary prescription is intrinsic in every straightening. -/
structure SolvedFiber (F : Form d) (M : Set P) (t : ℂ) where
  domains : OmittedCharts M t
  straight : ∀ i, StraightBoundary (domains.D i)
  H : Bool → ℂ → ℝ
  solved : ∀ i, FiberSolution (domains.D i) (omittedP F t (domains.a i)) (H i)
  estimate : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ frontier (domains.D i),
    ∀ s, ArcAt (domains.D i) s p → ∀ᶠ z in 𝓝[domains.D i] p,
      |H i z - straightProfile s (omittedP F t (domains.a i)) z| ≤ b * height (s z)

namespace SolvedFiber
variable (D : SolvedFiber F M t)

theorem unique (i : Bool) (J : ℂ → ℝ)
    (hj : FiberSolution (D.domains.D i) (omittedP F t (D.domains.a i)) J) :
    EqOn (D.H i) J (D.domains.D i) :=
  (D.solved i).unique hj (D.straight i) (D.domains.opened i) (D.domains.bounded i)

def active (w : ℂ) (i : Bool) : Prop :=
  w ≠ D.domains.a i ∧ flipCoord (D.domains.a i) w ∈ D.domains.D i

def value (w : ℂ) : ℝ :=
  if h : ∃ i, D.active w i then
    pullSolution d (D.domains.a h.choose) (D.H h.choose) w else 0

theorem germ {w : ℂ} {i : Bool} (hw : D.active w i) :
    D.value =ᶠ[𝓝 w] pullSolution d (D.domains.a i) (D.H i) := by
  have h₁ : ∀ᶠ y in 𝓝 w, y ≠ D.domains.a i := continuousAt_id.eventually_ne hw.1
  have h₂ := (flipCoord_hol hw.1).continuousAt.preimage_mem_nhds
    ((D.domains.opened i).mem_nhds hw.2)
  filter_upwards [h₁,h₂] with y hy hy'
  have h : ∃ j, D.active y j := ⟨i,hy,hy'⟩
  have he := D.domains.unique y h.choose i h.choose_spec.1 h.choose_spec.2 hy hy'
  rw [value,dif_pos h,he]

theorem equation {w : ℂ} (hw : affinePoint (t,w) ∉ M)
    {U : ℂ × ℂ → ℝ} (he : (fun z => U (t,z)) = D.value) :
    FiberEquation (affineFamily F U) t w := by
  obtain ⟨i,h₁,h₂⟩ := D.domains.covers w hw
  exact pull_equation (D.solved i) h₁ h₂ (by rw [he]; exact D.germ (i := i) ⟨h₁,h₂⟩)

end SolvedFiber

abbrev SolvedPencil (F : Form d) (M : Set P) :=
  ∀ t ∉ badParameters F M, SolvedFiber F M t

namespace SolvedPencil
variable (S : SolvedPencil F M)

def U (p : ℂ × ℂ) : ℝ :=
  if h : p.1 ∉ badParameters F M then (S p.1 h).value p.2 else 0

theorem curvature (t : ℂ) (ht : t ∉ badParameters F M)
    (w : ℂ) (hw : affinePoint (t,w) ∉ M) : FiberEquation (affineFamily F S.U) t w :=
  (S t ht).equation hw (by funext z; simp [U,ht])

/-- Three sufficient conditions on variation of the *constructed* solutions.
No existence, root enumeration, residue or limiting sum is assumed here. -/
structure Variation where
  distinguished : Distinguished F S.U
  regular : ∀ z ∉ badParameters F M, Nonempty (CutCharts F S.U z)
  critical : ∀ z ∈ badParameters F M, Degeneration F M S.U (badParameters F M) z

def atlas (hF : AtCenter F) (H : S.Variation) : PencilAtlas F M where
  U := S.U
  distinguished := H.distinguished
  regular z hz := (H.regular z hz).map fun D =>
    D.regular hF (fun w hw hd => hz (.inl ⟨w,hw,hd⟩))
  curvature := S.curvature
  critical := H.critical

end SolvedPencil
end Levi.ConePencil
