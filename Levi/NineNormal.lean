import Levi.NineNormalCone
import Levi.NineWeight
import Levi.NineOverlapDiff

/-!
# The normal tensor of a plaque graph

Its projective class varies strictly with the point. The multiplier on
overlaps is the same as the multiplier of the conormal in the graph
coordinates. Thus all strict comparisons can use one fixed matrix norm.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets ConeMetric

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y}
  {q p : X} {v : Vec}

theorem normal_ne (hA : Strong A) (ht : pt A q ∈ A.e.target) : normal A q ≠ 0 := by
  obtain ⟨i,hi⟩ := chart_cover (loc A q)
  rw [normal_at hA ht (rep_ne i _) (localLift_eq hi)]
  exact tensor_ne (conVec_ne hA ht _ hi) (rep_ne _ _)

theorem normal_not_smul (hA : Strong A) (hB : Strong B) (ht : pt A q ∈ A.e.target)
    (hu : pt B p ∈ B.e.target) (hne : loc A q ≠ loc B p) (a : ℂ) :
    normal B p ≠ a • normal A q := by
  obtain ⟨i,hi⟩ := chart_cover (loc A q)
  obtain ⟨j,hj⟩ := chart_cover (loc B p)
  rw [normal_at hA ht (rep_ne i _) (localLift_eq hi),
    normal_at hB hu (rep_ne j _) (localLift_eq hj)]
  refine tensor_not_proportional (rep_ne i _) (rep_ne j _) (conVec_ne hB hu _ hj) ?_ a
  exact fun he => hne (((localLift_eq hi).symm.trans he).trans (localLift_eq hj))

private def paired (A : GraphView K x) (u : Vec × ℂ) : Mat :=
  tensor (conVec A u.1 u.2) u.1

private theorem paired_diff (hA : Strong A) (hv : v ≠ 0)
    (ht : point v ∈ A.e.source) (g : ℂ) : DifferentiableAt ℂ (paired A) (v,g) := by
  have hd : DifferentiableAt ℂ (fun u : Vec × ℂ => conVec A u.1 u.2) (v,g) := by
    apply differentiableAt_pi.mpr
    intro i
    have h : DifferentiableAt ℂ (fun u : Vec × ℂ =>
        fderiv ℂ (A.e ∘ point) u.1 (Pi.single i 1)) (v,g) :=
      ((cone_analytic hA hv ht).fderiv.differentiableAt.comp (v,g)
        differentiableAt_fst).clm_apply (differentiableAt_const _)
    exact h.snd.sub (differentiableAt_snd.mul h.fst)
  exact (differentiable_tensor _).comp (v,g) (hd.prodMk differentiableAt_fst)

private def arg (A : GraphView K x) (i : Fin 3) (q : X) : Vec × ℂ :=
  (localLift A i (pt A q),graphSlope A.f q)

private theorem formula (hA : Strong A) (hq : q ∈ graphBox A.a A.b)
    (ht : pt A q ∈ A.e.target) {i : Fin 3} (hi : loc A q ∈ (chart i).source) :
    normal A =ᶠ[𝓝 q] (paired A ∘ arg A i) := by
  have hc : ContinuousAt (pt A) q := continuousAt_fst.prodMk
    (A.graph.smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq))
  filter_upwards [hc.preimage_mem_nhds (A.e.open_target.mem_nhds ht),
    ((A.e.continuousAt_symm ht).comp hc).preimage_mem_nhds
    ((chart i).open_source.mem_nhds hi)] with p hp hp'
  exact normal_at hA hp (rep_ne i _) (localLift_eq (A := A) (u := pt A p) hp')

private theorem paired_at (hA : Strong A) (ht : pt A q ∈ A.e.target)
    {i : Fin 3} (hi : loc A q ∈ (chart i).source) :
    DifferentiableAt ℂ (paired A) (arg A i q) := by
  apply paired_diff hA (rep_ne _ _)
  change point (localLift A i (pt A q)) ∈ A.e.source
  rw [localLift_eq hi]
  exact A.e.map_target ht

theorem normal_cont (hA : Strong A) (hq : q ∈ graphBox A.a A.b)
    (ht : pt A q ∈ A.e.target) : ContinuousAt (normal A) q := by
  obtain ⟨i,hi⟩ := chart_cover (loc A q)
  have hn := (isOpen_ball.prod isOpen_ball).mem_nhds hq
  have hp : ContinuousAt (pt A) q :=
    continuousAt_fst.prodMk (A.graph.smooth.continuousOn.continuousAt hn)
  have hl : ContinuousAt (localLift A i) (pt A q) :=
    (continuous_rep i).continuousAt.comp (A.inv _ ht i hi).continuousAt
  have hc : ContinuousAt (arg A i) q :=
    (hl.comp hp).prodMk (A.graph.slope_smooth.continuousOn.continuousAt hn)
  exact ((paired_at hA ht hi).continuousAt.comp hc).congr (formula hA hq ht hi).symm

theorem normal_hol (hA : Strong A) (hq : q ∈ graphBox A.a A.b)
    (ht : pt A q ∈ A.e.target) :
    DifferentiableAt ℂ (fun z => normal A (z,q.2)) q.1 := by
  obtain ⟨i,hi⟩ := chart_cover (loc A q)
  have hn := isOpen_ball.mem_nhds hq.1
  have hp : DifferentiableAt ℂ (fun z => pt A (z,q.2)) q.1 :=
    differentiableAt_id.prodMk ((A.graph.hol _ hq.2).differentiableAt hn)
  have hl : DifferentiableAt ℂ (localLift A i) (pt A q) :=
    (rep_analytic i _).differentiableAt.comp _ (A.inv _ ht i hi)
  have hs : DifferentiableAt ℂ (fun z => graphSlope A.f (z,q.2)) q.1 :=
    (plaqueSlope_holomorphic (f := A.f) isOpen_ball A.graph.hol hq.2).differentiableAt hn
  have hc : DifferentiableAt ℂ (fun z => arg A i (z,q.2)) q.1 :=
    (hl.comp (f := fun z => pt A (z,q.2)) q.1 hp).prodMk hs
  apply ((paired_at hA ht hi).comp (f := fun z => arg A i (z,q.2)) q.1 hc).congr_of_eventuallyEq
  have hh : Tendsto (fun z => (z,q.2)) (𝓝 q.1) (𝓝 q) := tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (formula hA hq ht hi).comp_tendsto hh

private theorem linear_covector (D : D₂ →L[ℂ] D₂) (g l : ℂ)
    (h : (D (1,0)).2 + g * (D (0,1)).2 = l * ((D (1,0)).1 + g * (D (0,1)).1))
    (u : D₂) : (D u).2 - l * (D u).1 =
      ((D (0,1)).2 - l * (D (0,1)).1) * (u.2 - g * u.1) := by
  have he : D u = u.1 • D (1,0) + u.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [he]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination u.1 * h

theorem normal_change (hA : Strong A) (hB : Strong B) (ht : pt A q ∈ A.e.target)
    (hu : pt B p ∈ B.e.target) (he : loc A q = loc B p)
    (hs : (dz A B (pt A q)).2 + graphSlope A.f q * (dw A B (pt A q)).2 =
      graphSlope B.f p * ((dz A B (pt A q)).1 + graphSlope A.f q * (dw A B (pt A q)).1)) :
    normal B p = scale A B (pt A q) (graphSlope B.f p) • normal A q := by
  let v := liftP (loc A q)
  have hv : v ≠ 0 := liftP_ne _
  have hev : point v = loc A q := point_liftP _
  have ha : point v ∈ A.e.source := by rw [hev]; exact A.e.map_target ht
  have hb : A.e.symm (pt A q) ∈ B.e.source := by
    change loc A q ∈ B.e.source
    rw [he]; exact B.e.map_target hu
  have heq : A.e (point v) = pt A q := by rw [hev]; exact A.e.right_inv ht
  have hd : DifferentiableAt ℂ (tr A B) (A.e (point v)) := by
    rw [heq]; exact transition_diff ht hb
  have hg : B.e ∘ point =ᶠ[𝓝 v] tr A B ∘ (A.e ∘ point) := by
    filter_upwards [(continuousAt_point hv).preimage_mem_nhds (A.e.open_source.mem_nhds ha)]
      with w hw
    simp only [tr,Function.comp_apply,A.e.left_inv (show point w ∈ _ from hw)]
  have hD := hg.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp (f := A.e ∘ point) v hd (cone_analytic hA hv ha).differentiableAt, Function.comp_apply,heq] at hD
  rw [normal_at hB hu hv (hev.trans he),normal_at hA ht hv hev]
  funext i j
  simp only [conVec,tensor,hD,ContinuousLinearMap.comp_apply,Pi.smul_apply,smul_eq_mul]
  rw [linear_covector _ (graphSlope A.f q) _ hs, mul_assoc]
  rfl

end Levi.CP2.Nine
