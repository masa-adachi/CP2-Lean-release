import Levi.Projective
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.PartialHomeomorph

/-!
# Standard complex charts on the projective plane

The projector model has the quotient topology from punctured ℂ³.
The three standard affine charts are homeomorphisms onto ℂ², and
the changes of coordinates are holomorphic wherever defined.
Indices run cyclically, with chart i recording coordinates i+1 and i+2
after dividing by coordinate i.
-/

noncomputable section
namespace Levi.CP2

open Topology Set

def project (v : {v : Vec // v ≠ 0}) : P := mk v.val v.property

theorem continuous_project : Continuous project := by
  have h : Continuous (fun v : {v : Vec // v ≠ 0} => proj v.val) :=
    continuous_iff_continuousAt.mpr fun v =>
      (continuousAt_proj v.property).comp continuousAt_subtype_val
  exact h.subtype_mk (fun v => (project v).property)

/-- Together with `mk_eq_iff`, this identifies the model with the quotient
of the punctured vector space by complex scaling. -/
theorem project_quotient : IsQuotientMap project := by
  let incl : Metric.sphere (0 : Vec) 1 → {v : Vec // v ≠ 0} :=
    fun v => ⟨v.val, sphere_ne v.property⟩
  have hi : Continuous incl :=
    continuous_subtype_val.subtype_mk (fun v => sphere_ne v.property)
  exact IsQuotientMap.of_comp hi continuous_project
    (show IsQuotientMap unit from
      IsQuotientMap.of_surjective_continuous unit_surjective continuous_unit)

/-- The representative in the chart with coordinate i normalized to one. -/
def lift (i : Fin 3) (p : P) : Vec := fun j => p.val j i / p.val i i

variable {i : Fin 3} {p : P} {v : Vec}

theorem lift_mk (i : Fin 3) (hv : v ≠ 0) (j : Fin 3) :
    lift i (mk v hv) j = v j / v i := by
  change proj v j i / proj v i i = v j / v i
  by_cases hi : v i = 0
  · simp [proj, hi]
  · exact proj_ratio hi j

theorem lift_self (hi : p.val i i ≠ 0) : lift i p i = 1 :=
  div_self hi

theorem lift_ne (hi : p.val i i ≠ 0) : lift i p ≠ 0 :=
  nonzero_of_coord (ne_of_eq_of_ne (lift_self hi) one_ne_zero)

theorem mk_lift (hi : p.val i i ≠ 0) : mk (lift i p) (lift_ne hi) = p := by
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  have h : v i ≠ 0 := proj_diag_ne.mp hi
  apply Eq.symm
  apply (mk_eq_iff hv _).mpr
  refine ⟨(v i)⁻¹, inv_ne_zero h, ?_⟩
  funext j
  rw [lift_mk, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem continuous_entry (i j : Fin 3) : Continuous (fun p : P => p.val i j) :=
  (continuous_apply_apply i j).comp continuous_subtype_val

theorem continuousAt_lift (hi : p.val i i ≠ 0) : ContinuousAt (lift i) p :=
  continuousAt_pi.mpr fun j =>
    (continuous_entry j i).continuousAt.div (continuous_entry i i).continuousAt hi

/-- Inserting a coordinate equal to one gives a section of projectivization. -/
def rep (i : Fin 3) (z : ℂ × ℂ) : Vec := fun j =>
  if j = i then 1 else if j = i + 1 then z.1 else z.2

@[simp] theorem rep_self (i : Fin 3) (z : ℂ × ℂ) : rep i z i = 1 := by
  simp [rep]

@[simp] theorem rep_first (i : Fin 3) (z : ℂ × ℂ) : rep i z (i + 1) = z.1 := by
  have h : ∀ k : Fin 3, k + 1 ≠ k := by decide
  simp [rep, h]

@[simp] theorem rep_second (i : Fin 3) (z : ℂ × ℂ) : rep i z (i + 2) = z.2 := by
  have h : ∀ k : Fin 3, k + 2 ≠ k := by decide
  have g : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  simp [rep, h, g]

theorem rep_ne (i : Fin 3) (z : ℂ × ℂ) : rep i z ≠ 0 :=
  nonzero_of_coord (ne_of_eq_of_ne (rep_self i z) one_ne_zero)

theorem rep_lift (hi : p.val i i ≠ 0) :
    rep i (lift i p (i+1), lift i p (i+2)) = lift i p := by
  funext j
  have h : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rcases h i j with rfl|rfl|rfl <;> simp [lift_self hi]

theorem rep_coord_analytic (i j : Fin 3) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun w => rep i w j) z := by
  by_cases h : j = i
  · simpa only [rep,h,if_true] using
      (analyticAt_const (𝕜 := ℂ) (x := z) (v := (1 : ℂ)))
  by_cases k : j = i + 1
  · simp only [rep, if_neg h, if_pos k]
    exact analyticAt_fst
  · simp only [rep, if_neg h, if_neg k]
    exact analyticAt_snd

theorem rep_analytic (i : Fin 3) (z : ℂ × ℂ) : AnalyticAt ℂ (rep i) z :=
  AnalyticAt.pi (f := fun j w => rep i w j) (fun j => rep_coord_analytic i j z)

theorem continuous_rep (i : Fin 3) : Continuous (rep i) :=
  continuous_iff_continuousAt.mpr fun z => (rep_analytic i z).continuousAt

/-- The usual complex affine chart on the nonvanishing locus of coordinate i. -/
def chart (i : Fin 3) : PartialHomeomorph P (ℂ × ℂ) where
  toFun p := (lift i p (i+1), lift i p (i+2))
  invFun z := mk (rep i z) (rep_ne i z)
  source := {p | p.val i i ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := proj_diag_ne.mpr (ne_of_eq_of_ne (rep_self i z) one_ne_zero)
  left_inv' p hp := by
    apply Subtype.ext
    change proj (rep i (lift i p (i+1), lift i p (i+2))) = p.val
    rw [rep_lift hp]
    exact congrArg Subtype.val (mk_lift hp)
  right_inv' z _ := by simp [lift_mk]
  open_source := isOpen_ne_fun (continuous_entry i i) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun p hp := by
    have h := continuousAt_pi.mp (continuousAt_lift (p := p) (i := i) hp)
    exact ((h (i + 1)).prodMk (h (i + 2))).continuousWithinAt
  continuousOn_invFun := (continuous_project.comp
    ((continuous_rep i).subtype_mk (rep_ne i))).continuousOn

theorem chart_cover (p : P) : ∃ i, p ∈ (chart i).source := by
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  obtain ⟨i,hi⟩ := nonzero_coord hv
  exact ⟨i,proj_diag_ne.mpr hi⟩

theorem chart_mem_iff (hv : v ≠ 0) : mk v hv ∈ (chart i).source ↔ v i ≠ 0 :=
  proj_diag_ne

theorem chart_mk (i : Fin 3) (hv : v ≠ 0) :
    chart i (mk v hv) = (v (i+1) / v i, v (i+2) / v i) :=
  Prod.ext (lift_mk i hv _) (lift_mk i hv _)

theorem chart_transition (i j : Fin 3) (p : P)
    (hi : p ∈ (chart i).source) (hj : p ∈ (chart j).source) :
    AnalyticAt ℂ (chart j ∘ (chart i).symm) (chart i p) := by
  have h : rep i (chart i p) j ≠ 0 := by
    apply (chart_mem_iff (rep_ne i (chart i p))).mp
    change (chart i).symm (chart i p) ∈ (chart j).source
    rwa [(chart i).left_inv hi]
  have a (k : Fin 3) := rep_coord_analytic i k (chart i p)
  have e : chart j ∘ (chart i).symm =
      fun z => (rep i z (j+1) / rep i z j, rep i z (j+2) / rep i z j) :=
    funext fun z => chart_mk j (rep_ne i z)
  rw [e]
  exact ((a (j+1)).div (a j) h).prod ((a (j+2)).div (a j) h)

end Levi.CP2
