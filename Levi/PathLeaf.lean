import Levi.ProjectiveFoliation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Real tangent paths in projective leaves

A real path with derivative `w` at `t` admits a complex extension differentiable
at the single point `t`, with the same derivative. This suffices for the
transverse differential in a presentation. Local constancy on intervals then
propagates leaf membership along the whole path.
-/

noncomputable section
namespace Levi.CP2
open Levi.FlowBox Set Filter Topology
variable {d : ℕ} {I : Type*} {F : Form d} {B : Boxes P I}

/-- Extension of a real path, preserving its first jet at one specified point. -/
private theorem extend_at {u : ℝ → Vec} {w : Vec} {t : ℝ} (hu : HasDerivAt u w t) :
    ∃ γ : ℂ → Vec, (∀ r : ℝ, γ r = u r) ∧ HasDerivAt γ w t := by
  let f := fun r : ℝ => u r - r • w
  have hf : HasDerivAt f 0 t := by
    simpa [f] using hu.sub ((hasDerivAt_id t).smul_const w)
  let γ := fun z : ℂ => f z.re + z • w
  refine ⟨γ,?_,?_⟩
  · intro r
    simp [γ,f,Complex.coe_smul]
  · have hr : HasFDerivAt (f ∘ Complex.re) (0 : ℂ →L[ℝ] Vec) (t : ℂ) := by
      have he : HasDerivAt f 0 (Complex.reCLM (t : ℂ)) := by simpa using hf
      convert he.hasFDerivAt.comp (t : ℂ) Complex.reCLM.hasFDerivAt using 1
      ext
      simp
    have hc : HasDerivAt (f ∘ Complex.re) (0 : Vec) (t : ℂ) := by
      apply hasDerivAt_iff_hasFDerivAt.mpr
      exact hasFDerivAt_of_restrictScalars ℝ hr (by ext; simp)
    simpa [γ, Function.comp_def] using hc.add ((hasDerivAt_id (t : ℂ)).smul_const w)

private theorem Presents.transverse_path (h : Presents F B) {u : ℝ → Vec} {t : ℝ}
    (hn : u t ≠ 0) {i : I} (hi : point (u t) ∈ (B.e i).source)
    {w : Vec} (hw : HasDerivAt u w t) (ht : (∑ j, F.A (u t) j * w j) = 0) :
    HasDerivAt (fun r => B.t i (point (u r))) 0 t := by
  obtain ⟨γ,hγ,hd⟩ := extend_at hw
  obtain ⟨a,_,ha⟩ := h.differential i (u t) hn hi
  simpa only [hγ,ht,mul_zero] using (ha γ t w (hγ t) hd).comp_ofReal

/-- A regular tangent path remains on the leaf of its initial point. -/
theorem Presents.leaf_of_path (h : Presents F B) (u : ℝ → Vec)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, u t ≠ 0 ∧ F.A (u t) ≠ 0)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∃ w : Vec, HasDerivAt u w t ∧ (∑ j, F.A (u t) j * w j) = 0) :
    point (u 1) ∈ B.atlas.leaf (point (u 0)) := by
  refine isPreconnected_Icc.induction₂
    (fun x y => point (u y) ∈ B.atlas.leaf (point (u x))) ?_
    (fun _ _ _ _ _ _ => B.atlas.leaf_trans) (fun _ _ _ _ => B.atlas.leaf_symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro x hx
  obtain ⟨hn,ha⟩ := hr x hx
  have hreg : B.atlas.regular (point (u x)) := by
    rw [point_eq hn]
    exact (h.regular _ hn).mpr ha
  obtain ⟨i,hi⟩ := hreg
  have hc : ContinuousAt (point ∘ u) x :=
    (continuousAt_point hn).comp ((ht x hx).choose_spec.1.continuousAt)
  have he : ∀ᶠ y in 𝓝 x, point (u y) ∈ (B.e i).source :=
    hc.preimage_mem_nhds ((B.e i).open_source.mem_nhds hi)
  obtain ⟨r,hrp,hb⟩ := Metric.eventually_nhds_iff.mp he
  let s := Icc (0:ℝ) 1 ∩ Metric.ball x r
  let f := fun t : ℝ => B.t i (point (u t))
  have hd : ∀ t ∈ s, HasDerivWithinAt f 0 s t := by
    intro t ht'
    obtain ⟨w,hw,htan⟩ := ht t ht'.1
    exact (h.transverse_path (hr t ht'.1).1 (hb ht'.2) hw htan).hasDerivWithinAt
  have hs : Convex ℝ s := (convex_Icc _ _).inter (convex_ball _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hrp)]
    with y hy hyb
  refine B.atlas.step_leaf ⟨i, hi, hb hyb, ?_⟩
  have hbound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (C := 0) hd (by simp) ⟨hy,hyb⟩ ⟨hx,Metric.mem_ball_self hrp⟩
  simpa [sub_eq_zero] using hbound

end Levi.CP2
