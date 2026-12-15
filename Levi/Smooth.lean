import Levi.Retain
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Smooth Levi-flat hypersurfaces in the projective plane

The local charts in the definition are real smooth ambient charts. Only
the complex one-dimensional slices in the hypersurface must be holomorphic.
A holomorphic foliation of the ambient surface plays no role in the definition.

When a regular ambient foliation tangent to these slices is given, we prove
that the hypersurface is saturated. Only the inverse flow boxes need to
have holomorphic lifts. The proof uses the one-variable removable
singularity theorem and the open mapping theorem.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology
open scoped ContDiff
open Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {K : Set P} {p : P}

/-- Centered smooth coordinates (z,s,r) with the hypersurface r=0.
All slices s=constant in r=0 are holomorphic in z. -/
structure SmoothPatch (K : Set P) (p : P) where
  e : PartialHomeomorph (ℂ × ℝ × ℝ) P
  src : 0 ∈ e.source
  center : e 0 = p
  smooth : ∀ y ∈ e.source, ∀ i, e y ∈ (chart i).source →
    ContDiffAt ℝ ∞ (chart i ∘ e) y ∧
    ContDiffAt ℝ ∞ (e.symm ∘ (chart i).symm) (chart i (e y))
  flat : ∀ y ∈ e.source, e y ∈ K ↔ y.2.2 = 0
  hol : ∀ z s, (z,s,0) ∈ e.source → ∀ i, e (z,s,0) ∈ (chart i).source →
    AnalyticAt ℂ (fun w : ℂ => chart i (e (w,s,0))) z

structure SmoothLeviFlat (K : Set P) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  patches : ∀ p ∈ K, Nonempty (SmoothPatch K p)

namespace SmoothPatch

variable (S : SmoothPatch K p)

def slice (z : ℂ) := S.e (z,0,0)

theorem base : S.slice 0 = p := S.center

theorem in_source : ∀ᶠ z in 𝓝 (0 : ℂ), (z,(0 : ℝ),(0 : ℝ)) ∈ S.e.source :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (S.e.open_source.mem_nhds S.src)

theorem in_set : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ K :=
  S.in_source.mono (fun _ hz => (S.flat _ hz).mpr rfl)

theorem varies : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z = p := by
  intro h
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 := by
    filter_upwards [S.in_source,h] with z hz he
    exact congrArg Prod.fst (S.e.injOn hz S.src (he.trans S.center.symm))
  obtain ⟨z,hz,hz'⟩ := (eventually_mem_nhdsWithin.and
    (he.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
  exact hz hz'

theorem slice_cont : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt S.slice z := by
  filter_upwards [S.in_source] with z hz
  exact (S.e.continuousAt hz).comp (f := fun w : ℂ => (w,0,0)) (continuous_id.prodMk continuous_const).continuousAt

theorem slice_analytic (i : Fin 3) (hi : p ∈ (chart i).source) :
    AnalyticAt ℂ (chart i ∘ S.slice) 0 :=
  S.hol 0 0 S.src i (by change S.e 0 ∈ _; rwa [S.center])

theorem lift_slice : ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ h : v z ≠ 0, CP2.mk (v z) h = S.slice z := by
  obtain ⟨i,hi⟩ := chart_cover p
  refine ⟨rep i ∘ (chart i ∘ S.slice), (rep_analytic _ _).comp (S.slice_analytic i hi), ?_⟩
  have h := S.slice_cont.self_of_nhds
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (chart i).source :=
    h.preimage_mem_nhds ((chart i).open_source.mem_nhds (by rwa [S.base]))
  filter_upwards [hs] with z hz
  exact ⟨rep_ne i _,(chart i).left_inv hz⟩

end SmoothPatch

theorem SmoothLeviFlat.discs (h : SmoothLeviFlat K) : HasDiscs K := by
  intro p hp
  obtain ⟨S⟩ := h.patches p hp
  obtain ⟨v,ha,he⟩ := S.lift_slice
  obtain ⟨hv,hp'⟩ := he.self_of_nhds
  refine ⟨v,hv,hp'.trans S.base,ha,?_,?_⟩
  · filter_upwards [he,S.in_set] with z hz hk
    obtain ⟨hn,eq⟩ := hz
    exact ⟨hn,by rwa [eq]⟩
  · intro hc
    apply S.varies
    filter_upwards [he,hc] with z hz hz'
    exact hz.choose_spec.symm.trans hz'.choose_spec

/-- Tangency along the central slice is a local first-integral condition. -/
def TangentTo (B : Boxes P I) (K : Set P) : Prop :=
  ∀ p ∈ K, ∀ i, p ∈ (B.e i).source → ∃ S : SmoothPatch K p,
    ∀ᶠ z in 𝓝 (0 : ℂ), B.t i (S.slice z) = B.t i p

private theorem const_of_deriv_near {x : ℂ} {f : ℂ → ℂ}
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

private theorem diff_of_composite {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : DifferentiableAt ℂ g (f z))
    (hn : deriv g (f z) ≠ 0) (hh : DifferentiableAt ℂ (g ∘ f) z) :
    DifferentiableAt ℂ f z := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
  have hd : Tendsto (dslope g (f z) ∘ f) (𝓝[≠] z) (𝓝 (deriv g (f z))) := by
    rw [← dslope_same]
    exact ((continuousAt_dslope_same.mpr hg).comp hf).continuousWithinAt.tendsto
  apply HasDerivAt.differentiableAt
    (f' := deriv (g ∘ f) z / deriv g (f z))
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (ht.div hd hn).congr' ?_
  filter_upwards [hd.eventually_ne hn] with w hw
  rw [Pi.div_apply, div_eq_iff hw, slope_def_field, slope_def_field, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, div_mul_eq_mul_div]
  exact congrArg (· / (w-z)) (sub_smul_dslope g (f z) (f w)).symm

/-- A continuous reparametrization through a holomorphic scalar coordinate
is holomorphic if the composite is holomorphic and nonconstant. -/
theorem reparam_analytic {f g : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z)
    (hg : AnalyticAt ℂ g (f 0)) (hh : AnalyticAt ℂ (g ∘ f) 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (f z) = g (f 0)) : AnalyticAt ℂ f 0 := by
  have ht := hf.self_of_nhds.tendsto
  have hder : ∀ᶠ w in 𝓝[≠] (f 0), deriv g w ≠ 0 := by
    apply hg.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    apply hn
    apply ht.eventually (p := fun w => g w = g (f 0))
    apply const_of_deriv_near
    filter_upwards [he,hg.eventually_analyticAt] with w hw ha
    exact hw ▸ ha.differentiableAt.hasDerivAt
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (g ∘ f) z - g (f 0) ≠ 0 := by
    apply (hh.sub (analyticAt_const (v := g (f 0)))).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    exact hn (he.mono fun _ hz => sub_eq_zero.mp hz)
  have ht' : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝[≠] (f 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, hne.mono fun z hz =>
      show f z ≠ f 0 from fun h => hz (sub_eq_zero.mpr (congrArg g h))⟩
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds,ht'.eventually hder,
      (ht.eventually hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hc hne' hga hha
    exact diff_of_composite hc hga.differentiableAt hne' hha.differentiableAt
  obtain ⟨U,hU,hop,h0⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hd)
  apply DifferentiableOn.analyticAt _ (hop.mem_nhds h0)
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hop.mem_nhds h0)).mp
  exact ⟨fun z hz => (hU z hz.1 hz.2).differentiableWithinAt, hf.self_of_nhds⟩

private theorem reparam_pair {f : ℂ → ℂ} {g : ℂ → ℂ × ℂ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z)
    (hg : AnalyticAt ℂ g (f 0)) (hh : AnalyticAt ℂ (g ∘ f) 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (f z) = g (f 0)) :
    𝓝 (f 0) ≤ map f (𝓝 0) := by
  have ha : AnalyticAt ℂ f 0 := by
    by_cases h : ∀ᶠ z in 𝓝 (0 : ℂ), (g (f z)).1 = (g (f 0)).1
    · exact reparam_analytic (g := Prod.snd ∘ g) hf (analyticAt_snd.comp hg)
        (analyticAt_snd.comp hh) (fun he => hn ((h.and he).mono fun _ hz => Prod.ext hz.1 hz.2))
    · exact reparam_analytic (g := Prod.fst ∘ g) hf (analyticAt_fst.comp hg)
        (analyticAt_fst.comp hh) h
  exact ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    (fun h => hn (h.mono fun _ hz => congrArg g hz))

/-- Convert inverse flow-box lifts back to ordinary affine coordinates. -/
theorem LiftedBoxes.affine (h : LiftedBoxes B) (i : I) (hp : p ∈ (B.e i).source)
    (j : Fin 3) (hj : p ∈ (chart j).source) :
    AnalyticAt ℂ (chart j ∘ (B.e i).symm) (B.e i p) := by
  obtain ⟨v,ha,he⟩ := h i p hp
  obtain ⟨hv,hp'⟩ := he.self_of_nhds
  have hn : v (B.e i p) j ≠ 0 := by
    apply (chart_mem_iff hv).mp
    rwa [hp',(B.e i).left_inv hp]
  have hcoord (k : Fin 3) : AnalyticAt ℂ (fun w => v w k) (B.e i p) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt _).comp ha
  apply (((hcoord (j+1)).div (hcoord j) hn).prod
    ((hcoord (j+2)).div (hcoord j) hn)).congr
  filter_upwards [he] with z hz
  obtain ⟨hnz,hez⟩ := hz
  rw [Function.comp_apply,← hez,chart_mk]
  rfl

theorem SmoothPatch.plaque_germ (S : SmoothPatch K p) (lifted : LiftedBoxes B)
    (i : I) (hi : p ∈ (B.e i).source)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), B.t i (S.slice z) = B.t i p) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm ((B.e i p).1 + z, (B.e i p).2) ∈ K := by
  obtain ⟨j,hj⟩ := chart_cover p
  let f := fun z => (B.e i (S.slice z)).1
  let m := fun z : ℂ => (z,(B.e i p).2)
  let g := chart j ∘ ((B.e i).symm ∘ m)
  have f0 : f 0 = (B.e i p).1 := by simp [f,S.base]
  have h0 : m (f 0) = B.e i p := by simp [m,f0]
  have hi' : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (B.e i).source :=
    S.slice_cont.self_of_nhds.preimage_mem_nhds ((B.e i).open_source.mem_nhds (by rwa [S.base]))
  have hj' : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (chart j).source :=
    S.slice_cont.self_of_nhds.preimage_mem_nhds ((chart j).open_source.mem_nhds (by rwa [S.base]))
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), (B.e i).symm (m (f z)) = S.slice z := by
    filter_upwards [hi',h] with z hz ht
    have he' : m (f z) = B.e i (S.slice z) := Prod.ext rfl ht.symm
    rw [he',(B.e i).left_inv hz]
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z := by
    filter_upwards [hi',S.slice_cont] with z hz hc
    exact ((B.e i).continuousAt hz |>.comp hc).fst
  have hg : AnalyticAt ℂ g (f 0) := by
    have hm : AnalyticAt ℂ m (f 0) := analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := chart j ∘ (B.e i).symm) (by rw [h0]; exact lifted.affine i hi j hj) hm
  have e : (chart j ∘ S.slice) =ᶠ[𝓝 (0 : ℂ)] g ∘ f :=
    he.mono fun _ hz => congrArg (chart j) hz.symm
  have hh := (S.slice_analytic j hj).congr e
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g (f z) = g (f 0) := by
    intro hc
    apply S.varies
    filter_upwards [e,hj',hc] with z hez hzs hzc
    apply (chart j).injOn hzs hj
    exact hez.trans (hzc.trans (e.self_of_nhds.symm.trans (congrArg (chart j) S.base)))
  have hm : ∀ᶠ w in map f (𝓝 0), (B.e i).symm (m w) ∈ K := by
    apply eventually_map.mpr
    filter_upwards [he,S.in_set] with z hz hk
    rwa [hz]
  have ht : Tendsto (fun z : ℂ => (B.e i p).1 + z) (𝓝 0) (𝓝 (f 0)) := by
    rw [f0]
    simpa using (show Tendsto (@id ℂ) (𝓝 0) (𝓝 0) from tendsto_id).const_add (B.e i p).1
  exact ht.eventually (hm.filter_mono (reparam_pair hf hg hh hn))

/-- Compatibility with a regular ambient foliation forces saturation.
This implication does not construct or assume an extension in the definition
of a smooth Levi-flat hypersurface. -/
theorem SmoothLeviFlat.regular_compact (h : SmoothLeviFlat K) (lifted : LiftedBoxes B)
    (reg : ∀ ⦃p⦄, p ∈ K → B.atlas.regular p) (tangent : TangentTo B K) :
    B.atlas.RegularCompact K := by
  apply regular_compact_of_plaque_germs h.nonempty h.compact reg
  intro p hp i hi
  obtain ⟨S,hs⟩ := tangent p hp i hi
  exact S.plaque_germ lifted i hi hs

variable {d : ℕ} {F : Form d}

/-- At every point some holomorphic lift of a central leaf germ is
annihilated by the ordinary homogeneous form along the whole germ. -/
def Form.Tangent (F : Form d) (K : Set P) : Prop :=
  ∀ p ∈ K, ∃ (S : SmoothPatch K p) (v : ℂ → Vec), AnalyticAt ℂ v 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : v z ≠ 0, CP2.mk (v z) hz = S.slice z ∧
      (∑ j, F.A (v z) j * deriv v z j) = 0

theorem Presents.tangent (h : Presents F B) (ht : F.Tangent K) : TangentTo B K := by
  intro p hp i hi
  obtain ⟨S,v,ha,hv⟩ := ht p hp
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (B.e i).source :=
    S.slice_cont.self_of_nhds.preimage_mem_nhds ((B.e i).open_source.mem_nhds (by rwa [S.base]))
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), point (v z) = S.slice z := by
    filter_upwards [hv] with z hz
    obtain ⟨hn,hp',_⟩ := hz
    exact (point_eq hn).trans hp'
  refine ⟨S,?_⟩
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w => B.t i (S.slice w)) 0 z := by
    filter_upwards [hv,he,he.eventually_nhds,hs,ha.eventually_analyticAt]
      with z hz hez he' hs' ha'
    obtain ⟨hn,_,hz'⟩ := hz
    obtain ⟨a,_,hd⟩ := h.differential i (v z) hn (by rwa [hez])
    have h0 := hd v z _ rfl ha'.differentiableAt.hasDerivAt
    rw [hz',mul_zero] at h0
    exact h0.congr_of_eventuallyEq (he'.mono fun _ e => congrArg (B.t i) e.symm)
  simpa only [S.base] using const_of_deriv_near hd

theorem Presents.smooth_regular_compact (h : Presents F B) (hK : SmoothLeviFlat K)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0) (ht : F.Tangent K) :
    B.atlas.RegularCompact K := by
  apply hK.regular_compact h.hol _ (h.tangent ht)
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  exact (h.regular v hv).mpr (reg v hv hp)

/-- For an ambient foliation with an invariant line, a smooth tangent
Levi-flat hypersurface cannot avoid all its singularities. -/
theorem Presents.no_smooth_levi_flat (h : Presents F B)
    {L : Vec →L[ℂ] ℂ} (hL : F.Invariant L)
    (reg : ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0) (ht : F.Tangent K) :
    ¬ SmoothLeviFlat K :=
  fun hK => h.no_regular_compact hL (h.smooth_regular_compact hK reg ht)

end Levi.CP2
