import Levi.Projective
import Levi.FlowBox
import Levi.LineZero

/-!
# Projective foliations and continuation along a tangent curve

The analytic coordinates, homogeneous form and their compatibility are
part of a presentation. No nonexistence, holonomy or intersection
assumption is used. The continuation argument applies even to a curve
which eventually encounters a singular point. It makes no assertion that
a leaf can be continued as a regular leaf *through* that point.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology
open Levi.FlowBox

/-- A total notation for composition and differentiation. Only values at
nonzero vectors are used in the projective statements below. -/
def point (v : Vec) : P := by
  classical
  exact if h : v ≠ 0 then mk v h else mk 1 one_ne_zero

theorem point_eq {v : Vec} (h : v ≠ 0) : point v = mk v h := by
  unfold point
  rw [dif_pos h]

theorem continuousAt_point {v : Vec} (h : v ≠ 0) : ContinuousAt point v := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (continuousAt_proj h).congr
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from h)] with w hw
  rw [Function.comp_apply, point_eq (show w ≠ 0 from hw)]
  rfl

/-- Homogeneous coefficients of an Euler-horizontal one-form. -/
structure Form (d : ℕ) where
  A : Vec → Vec
  entire : ∀ j, Differentiable ℂ (fun v => A v j)
  hom : ∀ (c : ℂ) v j, A (c • v) j = c ^ (d+1) * A v j
  radial : ∀ v, ∑ j, A v j * v j = 0

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

/-- On the cone over the line, the defining covector is proportional
to its linear equation. The proportionality factor is allowed to vanish. -/
def Form.Invariant (F : Form d) (L : Vec →L[ℂ] ℂ) : Prop :=
  L ≠ 0 ∧ ∀ v, v ≠ 0 → L v = 0 → ∃ c : ℂ, ∀ w, (∑ j, F.A v j * w j) = c * L w

theorem Form.Invariant.zero {L : Vec →L[ℂ] ℂ} (h : F.Invariant L) :
    ∃ v, v ≠ 0 ∧ L v = 0 ∧ F.A v = 0 :=
  Levi.LineZero.zero_on_line F.A F.entire F.hom L h.1 h.2

/-- Compatibility of the inverse flow boxes with the ambient complex
structure, expressed by local holomorphic lifts to punctured affine space. -/
def LiftedBoxes (B : Boxes P I) : Prop :=
  ∀ (i : I) (p : P), p ∈ (B.e i).source →
    ∃ v : ℂ × ℂ → Vec, AnalyticAt ℂ v (B.e i p) ∧
      ∀ᶠ z in 𝓝 (B.e i p), ∃ hz : v z ≠ 0, mk (v z) hz = (B.e i).symm z

/-- The transverse differential pulled back to the cone is a nonzero
multiple of the defining one-form. This links the *same* form to the
singular set and the plaques. No global transversality is assumed. -/
structure Presents (F : Form d) (B : Boxes P I) : Prop where
  hol : LiftedBoxes B
  regular : ∀ v (hv : v ≠ 0), B.atlas.regular (mk v hv) ↔ F.A v ≠ 0
  differential : ∀ (i : I) v, v ≠ 0 → point v ∈ (B.e i).source →
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (γ : ℂ → Vec) (t : ℂ) w, γ t = v → HasDerivAt γ w t →
      HasDerivAt (fun z => B.t i (point (γ z))) (a * ∑ j, F.A v j * w j) t

private theorem local_const {f : ℂ → ℂ} {x : ℂ}
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt f 0 z) : ∀ᶠ z in 𝓝 x, f z = f x := by
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun y hy => (hd hy).differentiableAt.differentiableWithinAt) ?_ hz
    (Metric.mem_ball_self hr)
  intro y hy
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hd hy).hasFDerivAt.fderiv]
  ext
  simp

/-- Clopen propagation in the parameter plane. Only points actually in
K need to have regular boxes. -/
theorem Presents.continue_curve (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (γ : ℂ → Vec) (hn : ∀ z, γ z ≠ 0)
    (ht : ∀ z, ∃ w, HasDerivAt γ w z ∧ (∑ j, F.A (γ z) j * w j) = 0)
    {z₀ : ℂ} (h₀ : point (γ z₀) ∈ K) : ∀ z, point (γ z) ∈ K := by
  let c := fun z => point (γ z)
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun z =>
    (continuousAt_point (hn z)).comp ((ht z).choose_spec.1.continuousAt)
  have hop : IsOpen (c ⁻¹' K) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨i, hi⟩ := hK.regular hz
    have hi' : ∀ᶠ y in 𝓝 z, c y ∈ (B.e i).source :=
      ((B.e i).open_source.preimage hc).mem_nhds hi
    have he : ∀ᶠ y in 𝓝 z, HasDerivAt (fun w => B.t i (c w)) 0 y := by
      filter_upwards [hi'] with y hy
      obtain ⟨a, _, ha⟩ := h.differential i (γ y) (hn y) hy
      obtain ⟨w, hw, heq⟩ := ht y
      simpa only [heq, mul_zero] using ha γ y w rfl hw
    filter_upwards [hi', local_const he] with y hy heq
    exact hK.saturated hz (B.atlas.step_leaf ⟨i,hi,hy,heq.symm⟩)
  have hall : c ⁻¹' K = univ :=
    IsClopen.eq_univ ⟨hK.compact.isClosed.preimage hc, hop⟩ ⟨z₀, h₀⟩
  intro z
  change z ∈ c ⁻¹' K
  rw [hall]
  trivial

/-- A regular compact saturated set is disjoint from every invariant line.
First find a singular direction w on the line, then join v to w on the
cone. The two directions cannot coincide since v is regular. -/
theorem Presents.avoids_line (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {L : Vec →L[ℂ] ℂ} (hinv : F.Invariant L) {v : Vec} (hv : v ≠ 0)
    (hp : CP2.mk v hv ∈ K) : L v ≠ 0 := by
  intro hl
  obtain ⟨w,hw,hlw,hzero⟩ := hinv.zero
  have hvw : ∀ c : ℂ, v ≠ c • w := by
    intro c he
    apply ((h.regular v hv).mp (hK.regular hp))
    rw [he]
    funext j
    rw [F.hom, hzero, Pi.zero_apply, mul_zero]
  let γ : ℂ → Vec := fun z => v + z • (w - v)
  have h0 : γ 0 = v := by simp [γ]
  have h1 : γ 1 = w := by simp [γ]
  have hn (z : ℂ) : γ z ≠ 0 := by
    by_cases hz : z = 1
    · rwa [hz, h1]
    intro he
    have he' : (1 - z) • v = (-z) • w := by
      rw [sub_smul, one_smul, neg_smul, eq_neg_iff_add_eq_zero]
      rw [show v - z • v + z • w = γ z by simp [γ, smul_sub]; abel]
      exact he
    have hi := congrArg (fun y : Vec => (1 - z)⁻¹ • y) he'
    simp only [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hz)), smul_smul] at hi
    exact hvw _ hi
  have ht (z : ℂ) : ∃ u, HasDerivAt γ u z ∧ (∑ j, F.A (γ z) j * u j) = 0 := by
    refine ⟨w - v, ?_, ?_⟩
    · simpa only [one_smul] using ((hasDerivAt_id z).smul_const (w - v)).const_add v
    · obtain ⟨a, ha⟩ := hinv.2 (γ z) (hn z) (by simp [γ,hl,hlw])
      rw [ha, map_sub, hlw, hl, sub_self, mul_zero]
  have hstart : point (γ 0) ∈ K := by rwa [h0, point_eq hv]
  have hend := h.continue_curve hK γ hn ht hstart 1
  rw [h1, point_eq hw] at hend
  exact (h.regular w hw).mp (hK.regular hend) hzero

end Levi.CP2
