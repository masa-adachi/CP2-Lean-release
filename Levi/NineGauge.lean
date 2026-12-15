import Levi.NineBasic
import Levi.NineNormal

/-! # Gauge obtained by pairing the holomorphic conormal tensor with its central value -/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y}
  {q : X} {z : ℂ} {r : Data}

def gauge (A : GraphView K x) (q : X) (z : ℂ) := factor (normal A q) (normal A (shift q z))
def Y (A : GraphView K x) (B : GraphView K y) (r : Data) (w : ℂ) :=
  ((dest A B r w).2 - B.f (middle A B r w)) / gauge B r.2.1 (Z A B r w)
def series (A : GraphView K x) (q : X) := jets A.f q (gauge A q)
def disk (C : Patch K) := closedBall (0:X) C.r
def valid (C : Patch K) (R : ℝ) : Prop :=
  ∀ q ∈ disk C, ∀ z ∈ closedBall (0:ℂ) R,
    (∀ᶠ u in 𝓝 (shift q z), good C.A u) ∧ gauge C.A q z ≠ 0
def admissible (A : GraphView K x) (B : GraphView K y) (r : Data) :=
  Match A B r ∧ ‖r.2.2‖ < len (normal A r.1)

theorem gauge_zero (h : Strong A) (a : good A q) : gauge A q 0 = (len (normal A q) : ℂ) := by
  rw [gauge,shift_zero,factor_self (normal_ne h a.2.1)]
theorem gauge_ne (h : Strong A) (a : good A q) : gauge A q 0 ≠ 0 := by
  rw [gauge_zero h a]
  exact_mod_cast (len_pos (normal_ne h a.2.1)).ne'
theorem gauge_cont (h : Strong A) (a : good A q) (b : good A (shift q z)) :
    ContinuousAt (fun p : X × ℂ => gauge A p.1 p.2) (q,z) :=
  by
  have h1 : ContinuousAt (fun p : X × ℂ => normal A p.1) (q,z) :=
    (normal_cont h a.1 a.2.1).comp (f := (Prod.fst : X × ℂ → X)) (x := (q,z)) continuousAt_fst
  have h2 : ContinuousAt (fun p : X × ℂ => normal A (shift p.1 p.2)) (q,z) :=
    (normal_cont h b.1 b.2.1).comp (x := (q,z)) (f := fun p : X × ℂ => shift p.1 p.2) continuous_shift.continuousAt
  exact (continuousAt_factor (normal_ne h a.2.1) (normal A (shift q z))).comp (x := (q,z))
    (f := fun p : X × ℂ => (normal A p.1, normal A (shift p.1 p.2))) (h1.prodMk h2)
theorem gauge_diff (h : Strong A) (b : good A (shift q z)) :
    DifferentiableAt ℂ (gauge A q) z := by
  have hg : DifferentiableAt ℂ (fun u => normal A (u,q.2)) (q.1+z) :=
    normal_hol h b.1 b.2.1
  exact (differentiable_factor _ _).comp _ (hg.comp z (differentiableAt_const _ |>.add differentiableAt_id))
theorem gauge_analytic (h : Strong A) (b : ∀ᶠ u in 𝓝 (shift q z), good A u) :
    AnalyticAt ℂ (gauge A q) z := by
  have hc : Continuous (shift q) := continuous_shift.comp (continuous_const.prodMk continuous_id)
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hc.continuousAt.eventually b).mono fun _ hu => gauge_diff h hu)
theorem gauge_lt (h : Strong A) (a : good A q) (b : good A (shift q z)) (hz : z ≠ 0) :
    ‖gauge A q z‖ < len (normal A (shift q z)) := by
  apply norm_factor_lt (normal_ne h a.2.1)
  apply normal_not_smul h h a.2.1 b.2.1
  intro e
  have he := congrArg A.e e
  rw [loc,loc,A.e.right_inv a.2.1,A.e.right_inv b.2.1] at he
  exact hz (by simpa [pt,shift] using (congrArg Prod.fst he).symm)

theorem Match.dest_zero (m : Match A B r) : dest A B r 0 = pt B r.2.1 := by
  rw [dest,line_zero,tr_eq m.a.self_of_nhds.2.1 m.b.self_of_nhds.2.1 m.eq]
theorem Match.Z_zero (m : Match A B r) : Z A B r 0 = 0 := by
  rw [Z,m.dest_zero]; exact sub_self _
theorem Match.Y_zero (m : Match A B r) : Y A B r 0 = 0 := by
  rw [Y,middle,m.Z_zero,shift_zero,m.dest_zero]
  simp [pt]
end Levi.CP2.Nine
