import Levi.NineOverlapDiff
import Levi.NineDefs

/-!
# Equality of the slopes on overlapping smooth charts

The horizontal derivative of a plaque is carried to the same complex
tangent line in the other chart. Invertibility of the chart transition
then gives a nonzero action on the normal quotient. The recovered
parameter is only differentiated where its derivative is supplied.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets

variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y}
    {q p : X} {s : D₂ → ℝ}

private theorem tr_center (_ha : good A q) (hb : good B p) (he : loc A q = loc B p) :
    tr A B (pt A q) = pt B p :=
  (congrArg B.e he).trans (B.e.right_inv hb.2.1)

private theorem in_source (hb : good B p) (he : loc A q = loc B p) :
    A.e.symm (pt A q) ∈ B.e.source :=
  by change loc A q ∈ _; rw [he]; exact B.e.map_target hb.2.1

private theorem tr_pt_cont (ha : good A q) (hb : good B p) (he : loc A q = loc B p) :
    Tendsto (tr A B ∘ pt A) (𝓝 q) (𝓝 (pt B p)) := by
  have hc : ContinuousAt (pt A) q := continuousAt_fst.prodMk
    (A.graph.smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ha.1))
  rw [← tr_center ha hb he]
  exact (transition_diff ha.2.1 (in_source hb he)).continuousAt.tendsto.comp hc.tendsto

private theorem tr_decomp {u : D₂} (v : D₂) :
    fderiv ℂ (tr A B) u v = v.1 • dz A B u + v.2 • dw A B u := by
  unfold dz dw
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

private theorem scale_ne {u : D₂} (ha : u ∈ A.e.target) (hb : A.e.symm u ∈ B.e.source)
    {g t : ℂ} (h : (dz A B u).2 + g * (dw A B u).2 =
      t * ((dz A B u).1 + g * (dw A B u).1)) : scale A B u t ≠ 0 := by
  intro hn
  have hw : (dw A B u).2 = t * (dw A B u).1 := sub_eq_zero.mp hn
  have hz : (dz A B u).2 = t * (dz A B u).1 := by rw [hw] at h; linear_combination h
  have h' : B.e.symm (B.e (A.e.symm u)) ∈ A.e.source := by
    rw [B.e.left_inv hb]
    exact A.e.map_target ha
  let v := fderiv ℂ (tr B A) (B.e (A.e.symm u)) (0,1)
  have hv : fderiv ℂ (tr A B) u v = (0,1) := by
    have e := transition_left (B.e.map_source hb) h' (0,1)
    rw [B.e.left_inv hb,A.e.right_inv ha] at e
    exact e
  have he : (fderiv ℂ (tr A B) u v).2 = t * (fderiv ℂ (tr A B) u v).1 := by
    rw [tr_decomp]
    simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,hz,hw]
    ring
  rw [hv] at he
  simp at he

private theorem slope (ha : ∀ᶠ r in 𝓝 q, good A r) (hb : good B p)
    (he : loc A q = loc B p) :
    (dz A B (pt A q)).2 + graphSlope A.f q * (dw A B (pt A q)).2 =
      graphSlope B.f p * ((dz A B (pt A q)).1 + graphSlope A.f q * (dw A B (pt A q)).1) := by
  obtain ⟨s,hs,hd,hr⟩ := hb.2.2.2
  have h := ha.self_of_nhds
  have hh := in_source hb he
  have hc := tr_center h hb he
  let u : ℂ → D₂ := fun z => tr A B (pt A (z,q.2))
  have hu : u q.1 = pt B p := hc
  have hi : HasDerivAt (fun z : ℂ => pt A (z,q.2)) (1,graphSlope A.f q) q.1 :=
    (hasDerivAt_id q.1).prodMk
      ((A.graph.hol _ h.1.2).differentiableAt (isOpen_ball.mem_nhds h.1.1)).hasDerivAt
  have du : HasDerivAt u (fderiv ℂ (tr A B) (pt A q) (1,graphSlope A.f q)) q.1 :=
    (transition_diff h.2.1 hh).hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => pt A (z,q.2)) q.1 hi
  have ds : DifferentiableAt ℝ (s ∘ u) q.1 :=
    (show DifferentiableAt ℝ s (u q.1) from hu.symm ▸ hd).comp _
      (du.differentiableAt.restrictScalars ℝ)
  have hp : ((u q.1).1,(s ∘ u) q.1) = p := by rw [Function.comp_apply,hu,hs]; rfl
  have hi' : Tendsto (fun z => (z,q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hr' : Tendsto u (𝓝 q.1) (𝓝 (pt B p)) := by
    rw [← hu]
    exact du.continuousAt.tendsto
  have hc' : ContinuousAt (fun z => A.e.symm (pt A (z,q.2))) q.1 :=
    (A.e.continuousAt_symm h.2.1).comp (f := fun z : ℂ => pt A (z,q.2)) hi.continuousAt
  have hv : ∀ᶠ z in 𝓝 q.1, (u z).2 = B.f ((u z).1,(s ∘ u) z) := by
    filter_upwards [hr'.eventually hr,hi'.eventually ha,hc'.preimage_mem_nhds
      (B.e.open_source.mem_nhds hh)] with z hz hz' hz''
    apply Eq.symm
    apply hz
    change B.e.symm (B.e (A.e.symm (pt A (z,q.2)))) ∈ K
    rw [B.e.left_inv (show A.e.symm (pt A (z,q.2)) ∈ B.e.source from hz'')]
    exact hz'.2.2.1
  have ht := disc_tangent B.graph du ds (hp.symm ▸ hb.1) hv
  rw [hp,tr_decomp] at ht
  simp only [one_smul,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] at ht
  exact ht.trans (mul_comm _ _)

theorem overlap (ha : ∀ᶠ r in 𝓝 q, good A r) (hb : ∀ᶠ r in 𝓝 p, good B r)
    (he : loc A q = loc B p) (hs : recovers B p s) :
    ∀ᶠ r in 𝓝 q, let v := tr A B (pt A r)
      let t := graphSlope B.f (v.1,s v)
      B.f (v.1,s v) = v.2 ∧ scale A B (pt A r) t ≠ 0 ∧
      (dz A B (pt A r)).2 + graphSlope A.f r * (dw A B (pt A r)).2 =
        t * ((dz A B (pt A r)).1 + graphSlope A.f r * (dw A B (pt A r)).1) := by
  have hd := ha.self_of_nhds
  have hd' := hb.self_of_nhds
  have ht := tr_pt_cont hd hd' he
  have hc : ContinuousAt (loc A) q := (A.e.continuousAt_symm hd.2.1).comp
    (show ContinuousAt (pt A) q from continuousAt_fst.prodMk
      (A.graph.smooth.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hd.1)))
  have hrec : Tendsto (fun r => ((tr A B (pt A r)).1,s (tr A B (pt A r)))) (𝓝 q) (𝓝 p) := by
    have h' := (continuousAt_fst.tendsto.comp ht).prodMk_nhds (hs.2.1.continuousAt.tendsto.comp ht)
    rw [hs.1] at h'
    exact h'
  filter_upwards [ha.eventually_nhds,hrec.eventually hb,ht.eventually hs.2.2,
    hc.preimage_mem_nhds (B.e.open_source.mem_nhds (in_source hd' he))] with r hA hB hr hsource
  let v := tr A B (pt A r)
  let b := (v.1,s v)
  have hsrc : loc A r ∈ B.e.source := hsource
  have hu : B.e.symm v = loc A r := B.e.left_inv hsrc
  have hgt := hA.self_of_nhds
  have hheight : B.f b = v.2 := hr (show B.e.symm v ∈ K from hu.symm ▸ hgt.2.2.1)
  have hem : loc A r = loc B b := hu.symm.trans (congrArg B.e.symm
    (show v = pt B b from Prod.ext rfl hheight.symm))
  have hd'' := slope hA hB hem
  exact ⟨hheight,scale_ne hgt.2.1 hsrc hd'',hd''⟩

end Levi.CP2.Nine
