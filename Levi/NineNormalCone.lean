import Levi.NineDefs
import Levi.ProjectiveTools

/-!
# Normal direction in homogeneous coordinates

Apply the conormal of a graph to the nine infinitesimal linear changes of
homogeneous coordinates. The resulting matrix is independent of the lift.
Its derivatives are computed using a local holomorphic representative.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets ConeMetric

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y}
  {q p : X} {v : Vec}

def conVec (A : GraphView K x) (v : Vec) (g : ℂ) : Vec :=
  fun i => let u := fderiv ℂ (A.e ∘ point) v (Pi.single i 1)
           u.2 - g * u.1

def normal (A : GraphView K x) (q : X) : Mat :=
  let v := liftP (loc A q)
  tensor (conVec A v (graphSlope A.f q)) v

theorem cone_analytic (hA : Strong A) (hv : v ≠ 0) (ht : point v ∈ A.e.source) :
    AnalyticAt ℂ (A.e ∘ point) v := by
  obtain ⟨i,hi⟩ := chart_cover (point v)
  apply ((hA.forward _ ht i hi).comp (f := chart i ∘ point) (chart_point hv hi)).congr
  filter_upwards [(continuousAt_point hv).preimage_mem_nhds ((chart i).open_source.mem_nhds hi)]
    with w hw
  simp only [Function.comp_apply,(chart i).left_inv (show point w ∈ (chart i).source from hw)]

private theorem cone_scale (hA : Strong A) (hv : v ≠ 0) (ht : point v ∈ A.e.source)
    {c : ℂ} (hc : c ≠ 0) (w : Vec) :
    fderiv ℂ (A.e ∘ point) (c • v) (c • w) = fderiv ℂ (A.e ∘ point) v w := by
  let L := c • ContinuousLinearMap.id ℂ Vec
  have ha : DifferentiableAt ℂ (A.e ∘ point) (L v) :=
    (cone_analytic hA (smul_ne_zero hc hv) (by rwa [point_smul hv hc])).differentiableAt
  have he : (A.e ∘ point) ∘ L =ᶠ[𝓝 v] A.e ∘ point := by
    filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with y hy
    exact congrArg A.e (point_smul (v := y) hy hc)
  exact DFunLike.congr_fun ((ha.hasFDerivAt.comp v L.hasFDerivAt).fderiv.symm.trans
    he.fderiv_eq) w

theorem normal_at (hA : Strong A) (ht : pt A q ∈ A.e.target)
    (hv : v ≠ 0) (he : point v = loc A q) :
    normal A q = tensor (conVec A v (graphSlope A.f q)) v := by
  have h0 := liftP_ne (loc A q)
  have he' : mk v hv = mk _ h0 := by rw [← point_eq hv,← point_eq h0,point_liftP,he]
  obtain ⟨c,hc,hc'⟩ := (mk_eq_iff hv h0).mp he'
  have hx : point v ∈ A.e.source := by rw [he]; exact A.e.map_target ht
  funext i j
  have hd := cone_scale hA hv hx hc (Pi.single i 1)
  rw [map_smul] at hd
  simp only [normal,hc',tensor,conVec,← hd,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul]
  ring

def localLift (A : GraphView K x) (i : Fin 3) : D₂ → Vec :=
  rep i ∘ (chart i ∘ A.e.symm)

theorem localLift_eq {u : D₂} {i : Fin 3} (hi : A.e.symm u ∈ (chart i).source) :
    point (localLift A i u) = A.e.symm u :=
  (point_eq (rep_ne i _)).trans ((chart i).left_inv hi)

theorem conVec_ne (hA : Strong A) (ht : pt A q ∈ A.e.target)
    (g : ℂ) {i : Fin 3} (hi : loc A q ∈ (chart i).source) :
    conVec A (localLift A i (pt A q)) g ≠ 0 := by
  let u := pt A q
  let r := localLift A i
  let D := fderiv ℂ (A.e ∘ point) (r u)
  have hd : DifferentiableAt ℂ r u := (rep_analytic i _).differentiableAt.comp u
    (A.inv u ht i hi)
  have hc : DifferentiableAt ℂ (A.e ∘ point) (r u) :=
    (cone_analytic hA (rep_ne i _) (by
      change point (localLift A i u) ∈ A.e.source
      rw [localLift_eq hi]
      exact A.e.map_target ht)).differentiableAt
  have he : (A.e ∘ point) ∘ r =ᶠ[𝓝 u] id := by
    filter_upwards [A.e.open_target.mem_nhds ht,(A.e.continuousAt_symm ht).preimage_mem_nhds
      ((chart i).open_source.mem_nhds hi)] with z hz hj
    change A.e (point (localLift A i z)) = z
    rw [localLift_eq (show A.e.symm z ∈ _ from hj),A.e.right_inv hz]
  let w := fderiv ℂ r u (0,1)
  have hD : D w = (0,1) := by
    have h := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ hc hd,fderiv_id] at h
    exact DFunLike.congr_fun h (0,1)
  let b : Vec →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ - g •
    ContinuousLinearMap.fst ℂ ℂ ℂ).comp D
  have hb : b w = 1 := by
    change (D w).2 - g * (D w).1 = 1
    rw [hD]; simp
  intro hn
  have hh (j : Fin 3) : b (Pi.single j 1) = 0 := congrFun hn j
  have hw : ∑ j, w j • (Pi.single j 1 : Vec) = w := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  apply one_ne_zero (α := ℂ)
  calc
    1 = b w := hb.symm
    _ = b (∑ j, w j • (Pi.single j 1 : Vec)) := congrArg b hw.symm
    _ = 0 := by simp [map_sum,hh]

end Levi.CP2.Nine
