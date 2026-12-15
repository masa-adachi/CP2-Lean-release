import Levi.LocalCovector
import Levi.LineGerm

/-!
# The holomorphic line field of a local projective atlas

The projective class of the transverse covector annihilates every
constant-transverse curve. Radial curves give the incidence relation.
In any affine pair of coordinates the field is computed by composing the
analytic covector with a local section of the punctured cone.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {I : Type*} {B : Boxes P I} {L : P → P}

def CoordField (B : Boxes P I) (L : P → P) : Prop :=
  ∀ (i : I) (v : Vec), v ≠ 0 → point v ∈ (B.e i).source →
    L (point v) = point (coeffT B i v)

theorem CoordField.annihilate (h : CoordField B L) (ha : ConeAtlas B)
    (hb : LiftedBoxes B) (i : I) (z : ℂ) (u : ℂ → Vec) (w : Vec)
    (hn : u z ≠ 0) (hi : point (u z) ∈ (B.e i).source)
    (hd : HasDerivAt u w z)
    (hc : ∀ᶠ t in 𝓝 z, B.t i (point (u t)) = B.t i (point (u z)))
    (v : Vec) (hv : v ≠ 0) (he : point v = L (point (u z))) :
    ∑ j, v j * w j = 0 := by
  have ht : DifferentiableAt ℂ (B.t i ∘ point) (u z) :=
    (ha.transverse i hn hi).differentiableAt
  have hz : fderiv ℂ (B.t i ∘ point) (u z) w = 0 :=
    (ht.hasFDerivAt.comp_hasDerivAt z hd).unique
      ((hasDerivAt_const z (B.t i (point (u z)))).congr_of_eventuallyEq hc)
  have hne := ha.coeff_ne hb i (u z) hn hi
  rw [h i _ hn hi,point_eq hv,point_eq hne] at he
  obtain ⟨c,_,rfl⟩ := (mk_eq_iff hne hv).mp he.symm
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,coeffT_apply,hz,mul_zero]

theorem CoordField.incident (h : CoordField B L) (ha : ConeAtlas B)
    (hb : LiftedBoxes B) (p : P) (hp : B.atlas.regular p) :
    Incident p (L p) := by
  obtain ⟨i,hi⟩ := hp
  intro u v hu hv hpu hpv
  let f := fun c : ℂ => c • u
  have hd : HasDerivAt f u 1 := by simpa [f] using (hasDerivAt_id (1:ℂ)).smul_const u
  have hn : f 1 ≠ 0 := by simpa [f] using hu
  have he : point (f 1) = p := by simpa [f] using hpu
  apply h.annihilate ha hb i 1 f _ hn (he.symm ▸ hi) hd _ v hv (by rwa [he])
  filter_upwards [continuousAt_id.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with c hc
  rw [he, show point (f c) = point u from point_smul hu hc, hpu]

private theorem CoordField.at_section (h : CoordField B L) (ha : ConeAtlas B)
    (hb : LiftedBoxes B) {p : P} (i : I) (hi : p ∈ (B.e i).source)
    (k : Fin 3) (hk : p ∈ (chart k).source) :
    ∃ f : D₂ → Vec, f (chart k p) ≠ 0 ∧ AnalyticAt ℂ f (chart k p) ∧
      L ∘ (chart k).symm =ᶠ[𝓝 (chart k p)] point ∘ f := by
  have hr (z : D₂) : point (rep k z) = (chart k).symm z := point_eq (rep_ne _ _)
  have hq : point (rep k (chart k p)) ∈ (B.e i).source := by
    rwa [hr,(chart k).left_inv hk]
  refine ⟨coeffT B i ∘ rep k,ha.coeff_ne hb i _ (rep_ne _ _) hq,
    (ha.coeff_analytic i _ (rep_ne _ _) hq).comp (rep_analytic _ _),?_⟩
  have ht := ((chart k).continuousAt_symm ((chart k).map_source hk)).tendsto
  rw [(chart k).left_inv hk] at ht
  filter_upwards [ht.eventually ((B.e i).open_source.eventually_mem hi)] with z hz
  simpa only [hr] using h i _ (rep_ne k z) (by rwa [hr])

theorem CoordField.line (h : CoordField B L) (ha : ConeAtlas B)
    (hb : LiftedBoxes B) (p : P) (hp : B.atlas.regular p) : LineAt L p := by
  obtain ⟨i,hi⟩ := hp
  refine ⟨h.incident ha hb p ⟨i,hi⟩,?_,?_⟩
  · obtain ⟨k,hk⟩ := chart_cover p
    obtain ⟨f,hn,hf,he⟩ := h.at_section ha hb i hi k hk
    have hc : ContinuousAt (L ∘ (chart k).symm) (chart k p) :=
      ((continuousAt_point hn).comp (f := f) hf.continuousAt).congr he.symm
    apply (hc.comp (f := chart k) ((chart k).continuousAt hk)).congr
    filter_upwards [(chart k).open_source.eventually_mem hk] with q hq
    simp only [Function.comp_apply,(chart k).left_inv hq]
  · intro k j hk hj
    obtain ⟨f,hn,hf,he⟩ := h.at_section ha hb i hi k hk
    have hm : point (f (chart k p)) ∈ (chart j).source := by
      change (point ∘ f) (chart k p) ∈ _
      rwa [← he.eq_of_nhds,Function.comp_apply,(chart k).left_inv hk]
    apply ((ConeMetric.chart_point hn hm).differentiableAt.comp (f := f)
      (chart k p) hf.differentiableAt).congr_of_eventuallyEq
    exact he.mono fun _ hq => congrArg (chart j) hq

end Levi.CP2
