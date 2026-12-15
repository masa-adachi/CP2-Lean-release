import Levi.NineAxes
import Levi.NineContract
import Levi.NineDisks
import Levi.NineFinite
import Levi.NinePhi
import Levi.NineSeries

/-! # Uniform transverse charts from a finite atlas of fixed graphs

We never choose an adapted unitary frame depending on the center. The
holomorphic pairing along a plaque gives the vertical scale. There is
one compact family of changes for each pair of fixed graphs. -/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {r : Data}

theorem compatible_axis (hA : Strong A) (hB : Strong B) (m : Match A B r) :
    Nonempty (Change.Compatible (coeff A.f r.1 (graphSlope A.f r.1) r.2.2)
      (series B r.2.1) (Z A B r) (Y A B r) (phi A B r)) := by
  have hh : AnalyticAt ℂ (gauge B r.2.1) 0 := gauge_analytic hB (by rw [shift_zero]; exact m.b)
  obtain ⟨hz,hy⟩ := axes_analytic hA hB m
  obtain ⟨ha,hb,hc,hd⟩ := ratio_analytic hA hB m
  exact m.compatible hh (gauge_ne hB m.b.self_of_nhds) (fun _ => rfl) hz hy ha hb hc hd

variable {I : Type} (D : I → Patch K)

/-- Each point of the hypersurface can be used as a new center. -/
def Cover : Prop := ∀ y ∈ K, ∃ j : I, ∃ q ∈ disk (D j), loc (D j).A q = y

/-- A center remembers the patch whose coordinates are being used. -/
abbrev Centers := (i : I) × ↥(disk (D i))

/-- The vertical Taylor coefficients in the moving gauge. -/
def family (u : Centers D) := series (D u.1).A u.2.val

theorem centered_zero (u : Centers D) (z : ℂ) : family D u 0 z = 0 := by
  simp [family,series,jets,coeff,graphJet,movingJet_zero]

theorem centered_hol {R : ℝ} (h : ∀ i, valid (D i) R) (u : Centers D)
    (n : ℕ) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) :
    DifferentiableAt ℂ (family D u n) z := by
  have ha := (h u.1 u.2.val u.2.property z hz).1
  exact (jets_analytic_at (D u.1).A.graph ha.self_of_nhds.1
    (gauge_analytic (D u.1).strong ha) n).differentiableAt

section
variable [Finite I] [Nonempty I]

theorem centered_bound {R : ℝ} (h : ∀ i, valid (D i) R) (n : ℕ) :
    ∃ M : ℝ, ∀ u : Centers D, ∀ z ∈ closedBall (0:ℂ) R, ‖family D u n z‖ ≤ M := by
  choose M he using fun i => bounded_series (h i) n
  obtain ⟨j,hj⟩ := Finite.exists_max M
  exact ⟨M j,fun u z hz => (he u.1 u.2.val u.2.property z hz).trans (hj _)⟩

/-- Coordinate estimates of (7.5), used before and after choosing the new center. -/
abbrev AxisBounds (z y : ℂ → ℂ) (d γ C : ℝ) : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ d → DifferentiableAt ℂ z t ∧ DifferentiableAt ℂ y t ∧
    ‖z t‖ ≤ C * ‖t‖ ∧ ‖y t‖ ≤ γ * ‖t‖ + C * ‖t‖ ^ 2

/-- The slope change stays bounded on the product of the same two disks. -/
abbrev SlopeChangeBounds (ψ : D₂ → ℂ) (d C : ℝ) : Prop :=
  ∀ t v : ℂ, ‖t‖ ≤ d → ‖v‖ ≤ d → DifferentiableAt ℂ ψ (t,v) ∧ ‖ψ (t,v)‖ ≤ C

def AtBound (A : GraphView K x) (B : GraphView K y) (r : Data) (d γ C : ℝ) : Prop :=
  AxisBounds (Z A B r) (Y A B r) d γ C ∧ SlopeChangeBounds (phi A B r) d C

/-- Take a common radius, contraction factor and bound over all ordered patch pairs. -/
theorem get_bounds {R : ℝ} (hr : 0 < R) (h : ∀ i, valid (D i) R) :
    ∃ d γ C : ℝ, 0 < d ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < C ∧
      ∀ i j r, r ∈ pairs (D i) (D j) R → AtBound (D i).A (D j).A r d γ C := by
  let U (i : I × I) := (D i.1).A
  let V (i : I × I) := (D i.2).A
  let s (i : I × I) := pairs (D i.1) (D i.2) R
  have hs (i) : IsCompact (s i) := pairs_compact (h i.1)
  have adm (i) (r) (e : r ∈ s i) : admissible (U i) (V i) r :=
    pairs_admissible (h i.1) hr e
  have matchAt (i) (r) (e : r ∈ s i) := (adm i r e).1
  have hZ (i) (r) (e : r ∈ s i) :=
    Z_regular (D i.1).strong (D i.2).strong (matchAt i r e)
  have hY (i) (r) (e : r ∈ s i) :=
    Y_regular (D i.1).strong (D i.2).strong (matchAt i r e)
  have hΦ (i) (r) (e : r ∈ s i) :=
    phi_reg (D i.1).strong (D i.2).strong (matchAt i r e) (matchAt i r e).den_ne
  obtain ⟨d,γ,C,hd,hγ,hγ',hC,H⟩ := finite_uniform_bounds hs
    (fun i => Z (U i) (V i)) (fun i => Y (U i) (V i)) (fun i => phi (U i) (V i))
    (fun i r e => ⟨(matchAt i r e).Z_zero,(matchAt i r e).Y_zero⟩)
    (fun i r e => deriv_continuous (hZ i r e))
    (fun i r e => deriv_continuous (hY i r e))
    (fun i r e => ((hZ i r e).and (hY i r e)).mono fun _ hp => ⟨hp.1.1,hp.2.1⟩)
    (fun i r e => derivative_lt (D i.1).strong (D i.2).strong (adm i r e))
    (fun i r e => (hΦ i r e).1)
    (fun i r e => (hΦ i r e).2)
  exact ⟨d,γ,C,hd,hγ,hγ',hC,fun i j => H (i,j)⟩

end

theorem family_eq (i : I) (q : X) (hq : q ∈ disk (D i)) (z : ℂ) :
    (fun j => family D ⟨i,q,hq⟩ j z) =
      coeff (D i).A.f (shift q z) (graphSlope (D i).A.f (shift q z)) (gauge (D i).A q z) := rfl

theorem family_at (i : I) (p : X) (hp : p ∈ disk (D i)) :
    family D ⟨i,p,hp⟩ = series (D i).A p := rfl

/-- A change of coordinates satisfying (7.5) and the formal compatibility law. -/
def Switch (g : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (d γ C : ℝ) : Prop :=
  ∃ (z y : ℂ → ℂ) (ψ : D₂ → ℂ),
    AxisBounds z y d γ C ∧ SlopeChangeBounds ψ d C ∧ Nonempty (Change.Compatible g f z y ψ)

theorem make_switch (hA : Strong A) (hB : Strong B) (m : Match A B r)
    {d γ C : ℝ} (h : AtBound A B r d γ C) :
    Switch (coeff A.f r.1 (graphSlope A.f r.1) r.2.2) (series B r.2.1) d γ C :=
  ⟨Z A B r,Y A B r,phi A B r,h.1,h.2,compatible_axis hA hB m⟩

theorem choose_switch {R d γ C : ℝ} (hr : 0 < R) (h : ∀ i, valid (D i) R)
    (hc : Cover D) (H : ∀ i j r, r ∈ pairs (D i) (D j) R → AtBound (D i).A (D j).A r d γ C)
    (u : Centers D) (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) :
    ∃ v : Centers D, Switch (fun n => family D u n z) (family D v) d γ C := by
  rcases u with ⟨i,⟨q,hq⟩⟩
  have hv := (h i q hq z (sphere_subset_closedBall hz)).1.self_of_nhds
  obtain ⟨j,p,hp,he⟩ := hc _ hv.2.2.1
  let r : Data := (shift q z,p,gauge (D i).A q z)
  have e : r ∈ pairs (D i) (D j) R := ⟨q,hq,z,hz,p,hp,he.symm,rfl⟩
  refine ⟨⟨j,p,hp⟩,?_⟩
  rw [family_eq D i q hq z, family_at D j p hp]
  exact make_switch (D i).strong (D j).strong (pairs_admissible (h i) hr e).1 (H i j r e)

variable [Finite I] [Nonempty I]

/-- Assemble the charts for the majorant estimate of Lemma 7.2. -/
theorem centered_charts {R : ℝ} (hr : 0 < R) (h : ∀ i, valid (D i) R)
    (hc : Cover D) : Nonempty (FormalCharts (Centers D) (family D) R) := by
  obtain ⟨d,γ,C,hd,hγ,hγ',hC,H⟩ := get_bounds D hr h
  exact ⟨{
    hR := hr
    γ := γ
    d := d
    e := d
    C₀ := C
    C₁ := C
    hγ := hγ
    contraction := hγ'
    hd := hd
    he := hd
    hC₀ := hC.le
    zero := fun u z _ => centered_zero D u z
    hol := centered_hol D h
    bounded := centered_bound D h
    change := choose_switch D hr h hc H
  }⟩

/-- Apply the majorant estimate at zero for every moving center. -/
theorem uniform_series (hc : Cover D) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧
      ∀ i, ∀ q ∈ disk (D i), ∀ n, ‖series (D i).A q n 0‖ * r^n ≤ B := by
  obtain ⟨i⟩ := ‹Nonempty I›
  letI : Nonempty (Centers D) := ⟨⟨i,0,mem_closedBall_self (D i).hr.le⟩⟩
  obtain ⟨R,hR,h⟩ := disks D
  obtain ⟨S⟩ := centered_charts D hR h hc
  obtain ⟨B,r,hB,hr,H⟩ := S.radius
  exact ⟨B,r,hB,hr,fun j q hq => (H ⟨j,q,hq⟩ 0 (mem_closedBall_self hR.le)).1⟩

end Levi.CP2.Nine
