import Levi.NineDefs

/-! # Fixed compact graph patches and the change of slope -/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets

structure Patch (K : Set P) where
  x : P
  A : GraphView K x
  strong : Strong A
  r : ℝ
  hr : 0 < r
  reg : ∀ q ∈ closedBall (0:X) r, ∀ᶠ u in 𝓝 q, good A u

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {q p : X}

@[simp] theorem shift_zero (q : X) : shift q 0 = q := by simp [shift]
theorem continuous_shift : Continuous (fun r : X × ℂ => shift r.1 r.2) := by
  unfold shift
  fun_prop

theorem cont_pt (hq : q ∈ graphBox A.a A.b) : ContinuousAt (pt A) q :=
  continuousAt_fst.prodMk
    (A.graph.smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq))

theorem cont_loc (h : good A q) : ContinuousAt (loc A) q :=
  (A.e.continuousAt_symm h.2.1).comp (cont_pt h.1)

theorem cont_slope (hq : q ∈ graphBox A.a A.b) : ContinuousAt (graphSlope A.f) q :=
  A.graph.slope_smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)

theorem tr_eq (_ha : pt A q ∈ A.e.target) (hb : pt B p ∈ B.e.target)
    (he : loc A q = loc B p) : tr A B (pt A q) = pt B p := by
  change B.e (loc A q) = _
  rw [he,loc,B.e.right_inv hb]

theorem Strong.transAt (h : Strong A) (k : Strong B) {u : D₂}
    (hu : u ∈ A.e.target) (hv : A.e.symm u ∈ B.e.source) :
    AnalyticAt ℂ (tr A B) u := by
  obtain ⟨i,hi⟩ := chart_cover (A.e.symm u)
  have ht := (A.e.continuousAt_symm hu).tendsto
  apply ((k.forward _ hv _ hi).comp (f := chart i ∘ A.e.symm) (h.inv _ hu _ hi)).congr
  filter_upwards [ht.eventually ((chart i).open_source.mem_nhds hi)] with z hz
  simp only [Function.comp_apply,tr,(chart i).left_inv hz]

theorem analytic_trans (h : Strong A) (k : Strong B)
    (ha : pt A q ∈ A.e.target) (hb : pt B p ∈ B.e.target)
    (he : loc A q = loc B p) : AnalyticAt ℂ (tr A B) (pt A q) := by
  apply h.transAt k ha
  change loc A q ∈ B.e.source
  rw [he]
  exact B.e.map_target hb

/-- Evaluate the forward derivative along an old vertical line. -/
abbrev Data := X × X × ℂ
def line (A : GraphView K x) (r : Data) (w : ℂ) : D₂ := (r.1.1,A.f r.1 + r.2.2*w)
def dest (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  tr A B (line A r w)
def Z (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  (dest A B r w).1 - r.2.1.1
def middle (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  shift r.2.1 (Z A B r w)
def midSlope (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  graphSlope B.f (middle A B r w)
def den (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  scale A B (line A r w) (midSlope A B r w)
def den1 (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  -(dw A B (line A r w)).1
def num (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  midSlope A B r w * (dz A B (line A r w)).1 - (dz A B (line A r w)).2 -
    graphSlope A.f r.1 * den A B r w
def num1 (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  (dz A B (line A r w)).1 - graphSlope A.f r.1 * den1 A B r w
def phi (A : GraphView K x) (B : GraphView K y) (r : Data) :=
  ratio (den A B r) (den1 A B r) (num A B r) (num1 A B r)

@[simp] theorem line_zero (A : GraphView K x) (r : Data) : line A r 0 = pt A r.1 := by
  simp only [line,pt,mul_zero,add_zero]

structure Match (A : GraphView K x) (B : GraphView K y) (r : Data) : Prop where
  a : ∀ᶠ u in 𝓝 r.1, good A u
  b : ∀ᶠ u in 𝓝 r.2.1, good B u
  eq : loc A r.1 = loc B r.2.1
  nz : r.2.2 ≠ 0


end Levi.CP2.Nine
