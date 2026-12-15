import Levi.StraightDefs

/-!
# An analytic fixed point equation on continuous paths

The path variable enters a term multiplied by the first complex parameter.
After subtracting the value of the field at the constant path, the resulting
map on pairs of parameters and paths has derivative the identity. The analytic
inverse function theorem gives both the local solution and uniqueness.
-/
noncomputable section
namespace Levi.CP2.Bundle
open Filter Topology

private def flatLinear : PlanePair →ₗ[ℂ] Paths where
  toFun := flatPath
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatPath_analytic (x : PlanePair) : AnalyticAt ℂ flatPath x :=
  flatLinear.toContinuousLinearMap.analyticAt x

private abbrev Param := PlanePair × Paths

private def shift (V : Paths → Paths) (u : Paths) (p : Param) : Param :=
  (p.1,p.2 - p.1.1 • (V p.2 - V u))

private theorem shift_analytic {V : Paths → Paths} {u : Paths} (hv : AnalyticAt ℂ V u) :
    AnalyticAt ℂ (shift V u) (0,u) := by
  have ha : AnalyticAt ℂ (fun p : Param => p.1.1) (0,u) :=
    analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℂ (fun p : Param => V p.2) (0,u) :=
    hv.comp (f := Prod.snd) analyticAt_snd
  exact analyticAt_fst.prod (analyticAt_snd.sub (ha.smul (hb.sub analyticAt_const)))

private theorem shift_fderiv {V : Paths → Paths} {u : Paths} (hv : AnalyticAt ℂ V u) :
    fderiv ℂ (shift V u) (0,u) = (ContinuousLinearEquiv.refl ℂ Param : Param →L[ℂ] Param) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := ((0 : PlanePair),u))
  have h₂ := hasFDerivAt_snd (𝕜 := ℂ) (p := ((0 : PlanePair),u))
  have ha := hasFDerivAt_fst.comp _ h₁
  have hb := (hv.differentiableAt.hasFDerivAt.comp _ h₂).sub (hasFDerivAt_const (V u) _)
  refine (h₁.prodMk (h₂.sub (ha.smul hb))).fderiv.trans ?_
  refine ContinuousLinearMap.ext fun p => ?_
  simp [ContinuousLinearMap.prod_apply]

private def rhs (V : Paths → Paths) (x e : PlanePair) (z : PlanePair) : Param :=
  (z,flatPath (x + z.2 • e) + z.1 • V (flatPath x))

private theorem rhs_analytic (V : Paths → Paths) (x e : PlanePair) :
    AnalyticAt ℂ (rhs V x e) 0 := by
  have h : AnalyticAt ℂ (fun z : PlanePair => x + z.2 • e) 0 :=
    analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  exact analyticAt_id.prod
    (((flatPath_analytic _).comp h).add (analyticAt_fst.smul analyticAt_const))

private theorem shift_eq (V : Paths → Paths) (x e : PlanePair) (z : PlanePair) (w : Paths) :
    shift V (flatPath x) (z,w) = rhs V x e z ↔
      w = flatPath (x + z.2 • e) + z.1 • V w := by
  simp only [shift,rhs,Prod.mk.injEq,true_and,smul_sub]
  rw [sub_eq_iff_eq_add,add_assoc,add_comm (z.1 • V (flatPath x)),sub_add_cancel]

theorem implicit_paths (V : Paths → Paths) (x e : PlanePair) (hv : AnalyticAt ℂ V (flatPath x)) :
    ∃ G : PlanePair → Paths, AnalyticAt ℂ G 0 ∧
      (∀ᶠ z in 𝓝 (0 : PlanePair), G z = flatPath (x + z.2 • e) + z.1 • V (G z)) ∧
      (∀ᶠ p in 𝓝 ((0 : PlanePair),flatPath x),
        p.2 = flatPath (x + p.1.2 • e) + p.1.1 • V p.2 → p.2 = G p.1) := by
  let u := flatPath x
  let p : Param := (0,u)
  have h := shift_analytic hv
  have hd := shift_fderiv hv
  have hs := h.hasStrictFDerivAt
  rw [hd] at hs
  let E := hs.toPartialHomeomorph (shift V u)
  have hp : p ∈ E.source := hs.mem_toPartialHomeomorph_source
  have he : rhs V x e 0 = E p := by
    change rhs V x e 0 = shift V (flatPath x) (0,flatPath x)
    simp [rhs,shift]
    exact zero_smul ℂ (V (flatPath x))
  have hi : AnalyticAt ℂ (E.symm : Param → Param) (rhs V x e 0) := by
    rw [he]
    exact E.analyticAt_symm' hp h hd
  have hr := rhs_analytic V x e
  refine ⟨fun z => (E.symm (rhs V x e z)).2,analyticAt_snd.comp (hi.comp hr),?_,?_⟩
  · have ht : rhs V x e 0 ∈ E.target := he.symm ▸ E.map_source hp
    filter_upwards [hr.continuousAt.eventually (E.eventually_right_inverse ht)] with z hz
    have hf : (E.symm (rhs V x e z)).1 = z := congrArg Prod.fst hz
    apply (shift_eq V x e z _).mp
    have hu : (z,(E.symm (rhs V x e z)).2) = E.symm (rhs V x e z) :=
      Prod.ext hf.symm rfl
    rw [hu]
    exact hz
  · filter_upwards [E.eventually_left_inverse hp] with q hq
    intro hq'
    have hq'' : E q = rhs V x e q.1 := (shift_eq V x e q.1 q.2).mpr hq'
    rw [← hq'',hq]

end Levi.CP2.Bundle
