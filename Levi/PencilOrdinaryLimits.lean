import Levi.PencilMatching
import Levi.PencilCommonTrace
import Levi.PencilOrdinarySetup
import Levi.PencilMotionError
import Levi.PencilCollarPair
import Levi.PencilSpatialVariation
import Levi.PencilSecantFiber

/-!
# Parameter differentiation on an ordinary member of the pencil

The compact core and the transported collar satisfy different equations.
The same local solutions supply their matching errors, through continuity
of the spatial derivative. Compactness on interior sets then suffices to
differentiate in the parameter, even at a moving evaluation point.
-/
noncomputable section
namespace Levi.ConePencil.SolvedPencil
open Set Filter Topology Levi.CP2 Levi.Transverse
open scoped ContDiff Classical

variable {d : ℕ} {F : Form d} {M : Set P} {S : SolvedPencil F M}
  {z a : ℂ} {D : Set ℂ} {Y : HeightRegions D}

/-- Data obtained before differentiating with respect to the pencil parameter. -/
structure OrdinaryBase (S : SolvedPencil F M) : Prop where
  closed : IsClosed M
  center : point ![0,0,1] ∉ M
  bad : IsClosed (badParameters F M)
  continuous : ∀ a t s, t ∉ badParameters F M → omittedPoint t a s ∉ M →
    ContinuousAt (S.localU a) (t,s)

namespace OrdinaryDomain
variable (H : S.OrdinaryDomain z a D) (R : S.OrdinaryBase)
  (hz : z ∉ badParameters F M)
  (A : CollarMotion (omittedFamily F a (S.localU a)) (omittedReal M a) z (frontier D))

include H R hz

private theorem matching (e : ℂ) :
    HeightRegions.MatchError A D (fiberQuot (Function.curry (S.localU a)) e)
      (fiberQuot A.logDensity e) := by
  intro w hw hn
  have h₁ := regular_chart a R.closed hz (H.inside w hw) R.bad
  exact A.quotient_error (Function.curry (S.localU a)) e hn
    (omittedFamily_holP _ _ _ _)
    (h₁.mono fun _ h => S.local_smooth a h.1 h.2)
    (S.continuous_spatial a R.closed hz (H.inside w hw) R.bad
      (h₁.mono fun _ h => R.continuous a _ _ h.1 h.2))

theorem comparison (hY : Y.Adapted A.W) (e : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in paramFilter z,
      Y.Pair (fiberQuot (Function.curry (S.localU a)) e p) (fiberQuot A.logDensity e p) B := by
  let f := fiberQuot (Function.curry (S.localU a)) e
  have herr := H.matching R hz A e
  obtain ⟨L,hL,h₁⟩ := HeightRegions.match_lower hY herr
  obtain ⟨N,hN,h₃⟩ := HeightRegions.match_upper hY herr
  obtain ⟨K,hK,hc⟩ := compact_allowance
    (P := fun p x B => ContDiffAt ℝ ∞ (f p) x ∧
      ∃ c : ℝ, 0 ≤ c ∧ |planarLap (f p) x - c * f p x| ≤ B)
    Y.compact (fun _ _ _ _ h ⟨hs,c,hc,he⟩ => ⟨hs,c,hc,he.trans h⟩)
    (fun w hw => S.secant_estimate a e R.closed hz R.bad (H.inside w (Y.core_inside hw))
      (H.cont w (Y.core_inside hw)))
  refine ⟨K + L + N,by positivity,?_⟩
  filter_upwards [hc,h₁,h₃,S.collar_pair A e R.closed R.center hz R.bad H.inside H.edge hY]
    with p hc' hl hu h
  refine ⟨by positivity,fun x hx => (hc' x hx).1,?_,h.collar_smooth,h.collar_equation,
    h.trace,h.edge_cont,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,he⟩ := (hc' x hx).2
    exact ⟨c,hc,he.trans (by linarith)⟩
  · intro w hw
    obtain ⟨x,hx,hh⟩ := hu w hw
    exact ⟨x,hx,hh.trans (add_le_add_left (by linarith) _)⟩
  · intro x hx
    obtain ⟨w,hw,hy,hh⟩ := hl x hx
    exact ⟨w,hw,hy,hh.trans (add_le_add_left (by linarith) _)⟩

theorem collar_estimate (hY : Y.Adapted A.W) (e : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in paramFilter z, ∀ w ∈ Y.collar,
      |fiberQuot A.logDensity e p w| ≤ C * Y.y w := by
  obtain ⟨B,hB,h⟩ := H.comparison R hz A hY e
  obtain ⟨r,hr⟩ := Y.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun w => w) Y.core from continuousOn_id)
  exact ⟨2*B+B*r^2,by positivity,h.mono fun _ hp => (hp.estimates hr).2⟩

theorem controlled : ∃ A : CollarMotion (omittedFamily F a (S.localU a))
    (omittedReal M a) z (frontier D), A.Controlled := by
  obtain ⟨A⟩ := H.motion
  obtain ⟨x,hx⟩ := H.nonempty
  obtain ⟨Y,hY,_⟩ := H.straight.regions H.opened H.bounded A.opened A.covers hx
  exact ⟨A,Y,hY,fun e _ => H.collar_estimate R hz A hY e⟩

include A in
private theorem local_bound (e : ℂ) (w : ℂ) (hw : w ∈ D) :
    ∃ C : ℝ, ∀ᶠ p in paramFilter z ×ˢ 𝓝 w,
      |fiberQuot (Function.curry (S.localU a)) e p.1 p.2| ≤ C := by
  obtain ⟨Y,hY,hw'⟩ := H.straight.regions H.opened H.bounded A.opened A.covers hw
  obtain ⟨B,_,h⟩ := H.comparison R hz A hY e
  obtain ⟨r,hr⟩ := Y.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun w => w) Y.core from continuousOn_id)
  refine ⟨5*B+3*B*r^2,?_⟩
  filter_upwards [tendsto_fst.eventually h,
    tendsto_snd.eventually (Y.cont.continuousAt.eventually (lt_mem_nhds hw'))] with p hp hx
  exact (hp.estimates hr).1 p.2 (show 1 ≤ Y.y p.2 from hx.le)

theorem moving (w : ℂ) (hw : w ∈ D) (e : ℂ) :
    Nonempty (MovingLimits (Function.curry (S.localU a)) (z,w) e) := by
  obtain ⟨A⟩ := H.motion
  obtain ⟨Y,hY,_⟩ := H.straight.regions H.opened H.bounded A.opened A.covers hw
  obtain ⟨c,g,hQ⟩ := S.interior_quotient a e R.closed hz R.bad H.inside H.cont
    (H.local_bound R hz A e)
  obtain ⟨C,_,hc⟩ := H.collar_estimate R hz A hY e
  have hn (x) (hx : x ∈ Y.collar) := hY.near x (Y.collar_inside hx) hx.2.le
  choose! b hb using fun x (hx : x ∈ Y.collar) =>
    H.matching R hz A e x (Y.collar_inside hx) (hn x hx)
  refine hQ.moving_of_trace (Y := Y) (C := C) (b := b) H.opened
    (fun p x => A.T (p.1,x)) ?_ ?_ hw
  · intro x hx
    exact (A.transport (hn x hx)).comp (tendsto_id.prodMk tendsto_const_nhds)
  · intro x hx p hp r hr
    have hl := hr.add ((hb x hx).comp (hp.prodMk (tendsto_const_nhds (x := x))))
    apply le_of_tendsto hl.abs
    filter_upwards [hp.eventually hc] with n h
    change |fiberQuot (Function.curry (S.localU a)) e (p n) (A.T ((p n).1,x)) +
      (fiberQuot A.logDensity e (p n) x -
      fiberQuot (Function.curry (S.localU a)) e (p n) (A.T ((p n).1,x)))| ≤ _
    rw [add_sub_cancel]
    exact h x hx

end OrdinaryDomain

theorem ordinary_estimates (R : S.OrdinaryBase)
    (h : ∀ t, ∀ ht : t ∉ badParameters F M, ∀ i,
      S.OrdinaryDomain t ((S t ht).domains.a i) ((S t ht).domains.D i)) :
    ∀ t, ∀ ht : t ∉ badParameters F M, S.OrdinaryEstimates t ht := by
  have hl : S.ScalarLimits := fun t ht i w hw e _ => (h t ht i).moving R ht w hw e
  exact fun t ht => S.ordinary_of_limits R.closed ht R.bad hl
    (fun i => (h t ht i).controlled R ht)

end Levi.ConePencil.SolvedPencil
